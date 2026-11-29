import ReflectZphi.Data.Cert3.C052.Base

namespace ReflectZphi.Data.Cert3.C052

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

def winCsL : List (List OK) := [[⟨1, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩, ⟨10, 0⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 2⟩], [⟨7, 4⟩, ⟨9, 5⟩, ⟨10, 5⟩, ⟨15, 5⟩], [⟨14, 8⟩, ⟨20, 10⟩], [], [], [⟨35, 20⟩], [⟨45, 25⟩], [], [], [], [⟨70, 40⟩], [], [], [], [], [], []]
theorem nw0 : winRows 3 0 D2 195 1 484 (4 * 0) 4 = winCsL.getD 0 [] := by decide +kernel
theorem nw1 : winRows 3 0 D2 195 1 484 (4 * 1) 4 = winCsL.getD 1 [] := by decide +kernel
theorem nw2 : winRows 3 0 D2 195 1 484 (4 * 2) 4 = winCsL.getD 2 [] := by decide +kernel
theorem nw3 : winRows 3 0 D2 195 1 484 (4 * 3) 4 = winCsL.getD 3 [] := by decide +kernel
theorem nw4 : winRows 3 0 D2 195 1 484 (4 * 4) 4 = winCsL.getD 4 [] := by decide +kernel
theorem nw5 : winRows 3 0 D2 195 1 484 (4 * 5) 4 = winCsL.getD 5 [] := by decide +kernel
theorem nw6 : winRows 3 0 D2 195 1 484 (4 * 6) 4 = winCsL.getD 6 [] := by decide +kernel
theorem nw7 : winRows 3 0 D2 195 1 484 (4 * 7) 4 = winCsL.getD 7 [] := by decide +kernel
theorem nw8 : winRows 3 0 D2 195 1 484 (4 * 8) 4 = winCsL.getD 8 [] := by decide +kernel
theorem nw9 : winRows 3 0 D2 195 1 484 (4 * 9) 4 = winCsL.getD 9 [] := by decide +kernel
theorem nw10 : winRows 3 0 D2 195 1 484 (4 * 10) 4 = winCsL.getD 10 [] := by decide +kernel
theorem nw11 : winRows 3 0 D2 195 1 484 (4 * 11) 4 = winCsL.getD 11 [] := by decide +kernel
theorem nw12 : winRows 3 0 D2 195 1 484 (4 * 12) 4 = winCsL.getD 12 [] := by decide +kernel
theorem nw13 : winRows 3 0 D2 195 1 484 (4 * 13) 4 = winCsL.getD 13 [] := by decide +kernel
theorem nw14 : winRows 3 0 D2 195 1 484 (4 * 14) 4 = winCsL.getD 14 [] := by decide +kernel
theorem nw15 : winRows 3 0 D2 195 1 484 (4 * 15) 4 = winCsL.getD 15 [] := by decide +kernel
theorem nw16 : winRows 3 0 D2 195 1 484 (4 * 16) 4 = winCsL.getD 16 [] := by decide +kernel
theorem nwr : winRows 3 0 D2 195 1 484 (4 * 17) 2 = [] := by decide +kernel
theorem norms_eq : windowNorms 3 0 D2 195 1 70 484 = normsL :=
  (windowNorms_of_chunks D2 195 1 484 4 17 2 (fun i => winCsL.getD i []) _
    (by intro i hi; interval_cases i; exacts [nw0, nw1, nw2, nw3, nw4, nw5, nw6, nw7, nw8, nw9, nw10, nw11, nw12, nw13, nw14, nw15, nw16]) nwr).trans
    (by decide +kernel)

end ReflectZphi.Data.Cert3.C052
