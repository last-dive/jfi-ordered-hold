"""Executed by verify.sh in a fresh, network-isolated Linux workspace."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import hashlib, json, os, re, resource, subprocess as sp, time

root=Path.cwd(); base=root/'base'; out=root.parent/'logs'; out.mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def require(ok, detail):
    if not ok: raise SystemExit(detail)

def dump(p,obj): p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n')

commands=[]; env=dict(os.environ); started=time.monotonic()

def run(name,args,negative=False):
    t=time.monotonic();dest=out/(name+'.log')
    with dest.open('w') as f:
        print('$',*args,file=f,flush=True); r=sp.run(args,env=env,stdout=f,stderr=sp.STDOUT)
    commands.append(dict(step=name,command=args,exit=r.returncode,seconds=round(time.monotonic()-t,2)))
    dump(out/'commands.json',commands)
    require((r.returncode==1) if negative else (r.returncode==0), f'{name}: unexpected exit {r.returncode}, see {dest}')
    return dest.read_text()

require('LEAN_PATH' not in env and not any(root.rglob('*.olean')),'nonempty initial local module search tree')
cache=Path('/opt/packages'); lock=json.loads((root/'lake-manifest.json').read_text())['packages']
parent=json.loads((base/'lake-manifest.json').read_text())['packages']; pins={p['name']:p['rev'] for p in lock if p['type']=='git'}
require(len(pins)==9 and pins=={p['name']:p['rev'] for p in parent} and pins['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474','dependency lock mismatch')
base_names={row.split('\t')[1] for row in (base/'tools/modules.tsv').read_text().splitlines()}|{'PaperInterfaces'}
local_names={'Named.'+p.stem for p in (root/'Named').glob('*.lean')}|{'Acceptance23'}
require(len(base_names)==85 and (base/'PaperInterfaces.lean').is_file(),'incomplete upstream inventory')
versions={}; libs=[]
for name,ref in pins.items():
    repo=cache/name; ver=sp.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()
    require(ver==ref,'wrong revision: '+name); versions[name]=ver
    lib=repo/'.lake/build/lib/lean'
    if lib.is_dir():
        for ns in {x.split('.')[0] for x in base_names|local_names}:
            require(not (lib/ns).exists() and not (lib/(ns+'.olean')).exists(),'shadowed module: '+ns)
        libs.append(lib)
lean=sp.check_output(['lean','--version'],text=True).strip();lake=sp.check_output(['lake','--version'],text=True).strip()
require(sp.check_output(['lean','--githash'],text=True).strip()=='819816b2e0a3bf405af45ae5c7af2491d8f5bee6','wrong Lean kernel')
envinfo=dict(lean=lean,lake=lake,revisions=versions,initial_project_oleans=0,cpus=len(os.sched_getaffinity(0)),network='disabled',external_cache='read-only')
dump(out/'environment.json',envinfo)
inputs=sorted([p for p in root.rglob('*') if p.is_file()]);inputs_text=''.join(f'{sha(p)}  {p.relative_to(root)}\n' for p in inputs);(out/'inputs.sha256').write_text(inputs_text)
source_units=sorted([*(root/'Named').glob('*.lean'), root/'Acceptance23.lean']);(out/'source.sha256').write_text(''.join(f'{sha(p)}  {p.relative_to(root)}\n' for p in source_units))
for p in source_units:
    require(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|partial\s+def|native_decide|implemented_by)\b',p.read_text()),f'forbidden source token: {p}')
(root/'.lake').mkdir(); (root/'.lake/packages').symlink_to(cache,target_is_directory=True)
text=run('cold-build',['lake','--no-cache','build','@ordered_hold/PaperInterfaces','Acceptance23'])
def local_modules(lib): return {'.'.join(p.relative_to(lib).with_suffix('').parts) for p in lib.rglob('*.olean')}
blib=base/'.lake/build/lib/lean';dlib=root/'.lake/build/lib/lean'
require(local_modules(blib)==base_names and local_modules(dlib)==local_names,'Lake module discovery or cold inventory mismatch')
built=re.findall(r'\bBuilt ([\w.]+) \(',text);require(Counter(built)==Counter(base_names|local_names),'build did not report the exact local inventory')
for manifest,ldir in [('base-build.sha256',blib),('build.sha256',dlib)]:
    prefix='build-base' if ldir==blib else 'build';(out/manifest).write_text(''.join(f'{sha(p)}  {prefix}/{p.relative_to(ldir)}\n' for p in sorted(ldir.rglob('*.olean'))))
env['LEAN_PATH']=os.pathsep.join(map(str,[dlib,blib,*libs]));compiler=['lean','-j2','-DwarningAsError=true']
text=run('axioms',compiler+['checks/Audit.lean']);wanted=set(re.findall(r'^#print axioms (\S+)$',(root/'checks/Audit.lean').read_text(),re.M))
checks={n:sorted(a.split(', ')) for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",text)}
allowed={'Classical.choice','Quot.sound','propext'}; required={'JFID.theoremOne','JFID.lemmaTwo_L1','JFID.theoremThree','JFID.CL.corollaryFour','NamedClient.extrema','NamedClient.packing','NamedClient.root','NamedClient.feedback'}
require(set(checks)==wanted and required<=wanted and all(set(v)<=allowed for v in checks.values()),'missing audit or nonstandard axiom')
for key,witness in [('WrongKernel','JFID.ProofTests.kernel_jump'),('WrongBlock','JFID.CL.ClosedTests.cross_weight')]:
    text=run(key,compiler+['checks/'+key+'.lean'],True);require(all(v in text for v in ['Type mismatch',witness,'= 1','= 0']) and 'timeout' not in text.lower(),'negative control failed for the wrong reason')
text=run('module-replay',['leanchecker','-v','Named','Acceptance23']); replay=re.findall(r'^replaying (\S+)$',text,re.M)
require(sorted(replay)==sorted(local_names),'incomplete or duplicate new-module replay')
closures={};expected={'T1':'JFID.theoremOne','L2':'JFID.lemmaTwo','T3':'JFID.theoremThree','C4':'JFID.CL.corollaryFour'}
for grp,first in expected.items():
    s=run('empty-'+grp,compiler+['--run','checks/ReplayNamed.lean',grp]);m=re.search(r'collected (\d+) constants; axioms=\[([^\]]+)\]',s);ok=re.search(r'^PASS: \[([^\]]+)\];',s,re.M)
    require(m and ok and ok[1].split(', ')[0]==first and set(m[2].split(', '))<=allowed,'incomplete empty-environment replay: '+grp)
    closures[grp]=dict(declarations=int(m[1]),targets=ok[1].split(', '),axioms=sorted(m[2].split(', ')))
full=env.get('HOLD_FULL')=='1'
base_audit={}; base_replayed=[]; base_closures={}
if full:
    tools=base/'tools'
    run('base-example',compiler+[str(tools/'ReadExample.lean')])
    text=run('base-axioms',compiler+[str(tools/'Audit.lean')])
    base_audit={n:sorted(v.split(', ')) for n,v in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",text)}
    require(set(base_audit)==set(re.findall(r'^#print axioms (\S+)$',(tools/'Audit.lean').read_text(),re.M)) and len(base_audit)==24 and all(set(v)<=allowed for v in base_audit.values()),'incomplete base axiom audit')
    text=run('WrongBranch',compiler+[str(tools/'WrongBranch.lean')],True)
    require(all(s in text for s in ['Type mismatch','CClient.unit_pole','= 1 / 2','1 / 2 < pole']),'incorrect zero-delay negative control')
    for prefix in sorted({n.split('.')[0] for n in base_names}):
        text=run('base-module-'+prefix,['leanchecker','-v',prefix]); base_replayed.extend(re.findall(r'^replaying (\S+)$',text,re.M))
    require(sorted(base_replayed)==sorted(base_names),'incomplete base module replay')
    for name,targets in [('ReplayValue',['JFIC.family_value']),('ReplaySeparation',['JFI180.separation180','JFI180.Eq101.plant_mulVec','JFI180.represents_raw','JFI180.held_active','JFI180.held_before'])]:
        text=run(name,compiler+['--run',str(tools/(name+'.lean'))]); m=re.search(r'collected (\d+) constants; axioms=\[([^\]]+)\]',text); ok=re.search(r'^PASS: \[([^\]]+)\];',text,re.M)
        require(m and ok and ok[1].split(', ')==targets and set(m[2].split(', '))<=allowed,'missing replay: '+name)
        base_closures[name]=dict(targets=targets,declarations=int(m[1]),axioms=sorted(m[2].split(', ')))
require(all(sha(p)==r[:64] for p,r in zip(inputs,inputs_text.splitlines())),'source changed during build')
r=dict(status='PASS',mode='full' if full else 'named',base_axioms=base_audit,base_replayed=sorted(base_replayed),base_closures=base_closures,completed_utc=datetime.now(timezone.utc).isoformat(timespec='seconds'),paper='Theorems 1 and 3, Lemma 2 and Corollary 4',
       named_results={'T1':{'status':'PASS','declaration':expected['T1'],'client':'NamedClient.extrema'},'L2':{'status':'PASS','declaration':expected['L2'],'quotient':'JFID.lemmaTwo_L1','client':'NamedClient.packing'},'T3':{'status':'PASS','declaration':expected['T3'],'reused':'JFI.phaseOne','client':'NamedClient.root'},'C4':{'status':'PASS','declaration':expected['C4'],'client':'NamedClient.feedback'}},
       environment=envinfo,cold_upstream_modules=sorted(base_names),cold_stage23_modules=sorted(local_names),stage23_replayed=sorted(replay),axiom_reports=checks,
       empty_environment_closures=closures,semantic_regressions=['L1 noncontinuous endpoint & vanishing mesh','exact kernel jump and negative quadratic form','two-dimensional weighted Bochner signal and ordered ties','non-diagonal block metric, nonzero feedback, true positive rate at zero and prescribed rate','shifted state but unshifted output row'],
       negative_controls={'WrongKernel':'Type mismatch; wrong floor endpoint','WrongBlock':'Type mismatch; a genuine within-block off-diagonal entry is not zero'},elapsed_seconds=round(time.monotonic()-started,2),max_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
       source_manifest_sha256=sha(out/'source.sha256'),trust='New local objects built from source; pinned third-party cache reused. Four separately checked proof closures replayed in initially empty environments of the same Lean kernel, not an independent prover. Counts overlap.')
dump(out/'receipt.json',r);print('PASS: 4/4 named statements; cold modules',len(base_names),'+',len(local_names),'; stage23 replays',len(replay),'; axiom reports',len(checks),'; empty environments', {k:v['declarations'] for k,v in closures.items()},flush=True)
