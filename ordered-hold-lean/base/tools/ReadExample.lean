import PaperInterfaces

#check JFIWeighted.phaseB       -- all admissible schedules, actual half-line norms
#check JFI180.separation180     -- one closed-loop plant, all its admissible timings

example : ¬ JFI180.MatrixCert (JFI180.split JFI180.h1 JFI180.d)
    (JFI180.split JFI180.h2 JFI180.d) := JFI180.separation180.2.2
