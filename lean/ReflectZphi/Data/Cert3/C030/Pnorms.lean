import ReflectZphi.Data.Cert3.C030.Base

namespace ReflectZphi.Data.Cert3.C030

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

def winCsL : List (List OK) := [[⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨7, 1⟩, ⟨4, 2⟩, ⟨6, 2⟩, ⟨14, 2⟩], [⟨7, 4⟩, ⟨9, 5⟩, ⟨12, 5⟩], [⟨14, 8⟩], [⟨17, 9⟩, ⟨18, 10⟩, ⟨24, 10⟩], [], [], [⟨34, 18⟩], [⟨39, 22⟩], [], [], [], [], [], [], [⟨78, 44⟩], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
theorem nw0 : winRows 3 0 D2 195 1 657 (3 * 0) 3 = winCsL.getD 0 [] := by decide +kernel
theorem nw1 : winRows 3 0 D2 195 1 657 (3 * 1) 3 = winCsL.getD 1 [] := by decide +kernel
theorem nw2 : winRows 3 0 D2 195 1 657 (3 * 2) 3 = winCsL.getD 2 [] := by decide +kernel
theorem nw3 : winRows 3 0 D2 195 1 657 (3 * 3) 3 = winCsL.getD 3 [] := by decide +kernel
theorem nw4 : winRows 3 0 D2 195 1 657 (3 * 4) 3 = winCsL.getD 4 [] := by decide +kernel
theorem nw5 : winRows 3 0 D2 195 1 657 (3 * 5) 3 = winCsL.getD 5 [] := by decide +kernel
theorem nw6 : winRows 3 0 D2 195 1 657 (3 * 6) 3 = winCsL.getD 6 [] := by decide +kernel
theorem nw7 : winRows 3 0 D2 195 1 657 (3 * 7) 3 = winCsL.getD 7 [] := by decide +kernel
theorem nw8 : winRows 3 0 D2 195 1 657 (3 * 8) 3 = winCsL.getD 8 [] := by decide +kernel
theorem nw9 : winRows 3 0 D2 195 1 657 (3 * 9) 3 = winCsL.getD 9 [] := by decide +kernel
theorem nw10 : winRows 3 0 D2 195 1 657 (3 * 10) 3 = winCsL.getD 10 [] := by decide +kernel
theorem nw11 : winRows 3 0 D2 195 1 657 (3 * 11) 3 = winCsL.getD 11 [] := by decide +kernel
theorem nw12 : winRows 3 0 D2 195 1 657 (3 * 12) 3 = winCsL.getD 12 [] := by decide +kernel
theorem nw13 : winRows 3 0 D2 195 1 657 (3 * 13) 3 = winCsL.getD 13 [] := by decide +kernel
theorem nw14 : winRows 3 0 D2 195 1 657 (3 * 14) 3 = winCsL.getD 14 [] := by decide +kernel
theorem nw15 : winRows 3 0 D2 195 1 657 (3 * 15) 3 = winCsL.getD 15 [] := by decide +kernel
theorem nw16 : winRows 3 0 D2 195 1 657 (3 * 16) 3 = winCsL.getD 16 [] := by decide +kernel
theorem nw17 : winRows 3 0 D2 195 1 657 (3 * 17) 3 = winCsL.getD 17 [] := by decide +kernel
theorem nw18 : winRows 3 0 D2 195 1 657 (3 * 18) 3 = winCsL.getD 18 [] := by decide +kernel
theorem nw19 : winRows 3 0 D2 195 1 657 (3 * 19) 3 = winCsL.getD 19 [] := by decide +kernel
theorem nw20 : winRows 3 0 D2 195 1 657 (3 * 20) 3 = winCsL.getD 20 [] := by decide +kernel
theorem nw21 : winRows 3 0 D2 195 1 657 (3 * 21) 3 = winCsL.getD 21 [] := by decide +kernel
theorem nw22 : winRows 3 0 D2 195 1 657 (3 * 22) 3 = winCsL.getD 22 [] := by decide +kernel
theorem nw23 : winRows 3 0 D2 195 1 657 (3 * 23) 3 = winCsL.getD 23 [] := by decide +kernel
theorem nw24 : winRows 3 0 D2 195 1 657 (3 * 24) 3 = winCsL.getD 24 [] := by decide +kernel
theorem nw25 : winRows 3 0 D2 195 1 657 (3 * 25) 3 = winCsL.getD 25 [] := by decide +kernel
theorem nw26 : winRows 3 0 D2 195 1 657 (3 * 26) 3 = winCsL.getD 26 [] := by decide +kernel
theorem nw27 : winRows 3 0 D2 195 1 657 (3 * 27) 3 = winCsL.getD 27 [] := by decide +kernel
theorem nw28 : winRows 3 0 D2 195 1 657 (3 * 28) 3 = winCsL.getD 28 [] := by decide +kernel
theorem nw29 : winRows 3 0 D2 195 1 657 (3 * 29) 3 = winCsL.getD 29 [] := by decide +kernel
theorem nw30 : winRows 3 0 D2 195 1 657 (3 * 30) 3 = winCsL.getD 30 [] := by decide +kernel
theorem nwr : winRows 3 0 D2 195 1 657 (3 * 31) 2 = [] := by decide +kernel
theorem norms_eq : windowNorms 3 0 D2 195 1 95 657 = normsL :=
  (windowNorms_of_chunks D2 195 1 657 3 31 2 (fun i => winCsL.getD i []) _
    (by intro i hi; interval_cases i; exacts [nw0, nw1, nw2, nw3, nw4, nw5, nw6, nw7, nw8, nw9, nw10, nw11, nw12, nw13, nw14, nw15, nw16, nw17, nw18, nw19, nw20, nw21, nw22, nw23, nw24, nw25, nw26, nw27, nw28, nw29, nw30]) nwr).trans
    (by decide +kernel)

end ReflectZphi.Data.Cert3.C030
