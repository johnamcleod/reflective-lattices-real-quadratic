import ReflectZphi.Data.Cert3.C031.Base

namespace ReflectZphi.Data.Cert3.C031

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

def winCsL : List (List OK) := [[⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 1⟩, ⟨4, 2⟩, ⟨8, 2⟩, ⟨7, 4⟩], [⟨9, 5⟩, ⟨11, 6⟩, ⟨15, 7⟩, ⟨14, 8⟩], [⟨22, 12⟩], [], [], [⟨51, 29⟩], [], [], [], []]
theorem nw0 : winRows 3 0 D2 195 1 349 (5 * 0) 5 = winCsL.getD 0 [] := by decide +kernel
theorem nw1 : winRows 3 0 D2 195 1 349 (5 * 1) 5 = winCsL.getD 1 [] := by decide +kernel
theorem nw2 : winRows 3 0 D2 195 1 349 (5 * 2) 5 = winCsL.getD 2 [] := by decide +kernel
theorem nw3 : winRows 3 0 D2 195 1 349 (5 * 3) 5 = winCsL.getD 3 [] := by decide +kernel
theorem nw4 : winRows 3 0 D2 195 1 349 (5 * 4) 5 = winCsL.getD 4 [] := by decide +kernel
theorem nw5 : winRows 3 0 D2 195 1 349 (5 * 5) 5 = winCsL.getD 5 [] := by decide +kernel
theorem nw6 : winRows 3 0 D2 195 1 349 (5 * 6) 5 = winCsL.getD 6 [] := by decide +kernel
theorem nw7 : winRows 3 0 D2 195 1 349 (5 * 7) 5 = winCsL.getD 7 [] := by decide +kernel
theorem nw8 : winRows 3 0 D2 195 1 349 (5 * 8) 5 = winCsL.getD 8 [] := by decide +kernel
theorem nw9 : winRows 3 0 D2 195 1 349 (5 * 9) 5 = winCsL.getD 9 [] := by decide +kernel
theorem nwr : winRows 3 0 D2 195 1 349 (5 * 10) 1 = [] := by decide +kernel
theorem norms_eq : windowNorms 3 0 D2 195 1 51 349 = normsL :=
  (windowNorms_of_chunks D2 195 1 349 5 10 1 (fun i => winCsL.getD i []) _
    (by intro i hi; interval_cases i; exacts [nw0, nw1, nw2, nw3, nw4, nw5, nw6, nw7, nw8, nw9]) nwr).trans
    (by decide +kernel)

end ReflectZphi.Data.Cert3.C031
