import ReflectZphi.Data.Cert3.C003.Base

namespace ReflectZphi.Data.Cert3.C003

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

def winCsL : List (List OK) := [[⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨4, 2⟩, ⟨5, 2⟩, ⟨7, 4⟩, ⟨10, 4⟩], [⟨14, 8⟩, ⟨16, 9⟩], [⟨32, 18⟩], [], [], []]
theorem nw0 : winRows 3 0 D2 195 1 285 (7 * 0) 7 = winCsL.getD 0 [] := by decide +kernel
theorem nw1 : winRows 3 0 D2 195 1 285 (7 * 1) 7 = winCsL.getD 1 [] := by decide +kernel
theorem nw2 : winRows 3 0 D2 195 1 285 (7 * 2) 7 = winCsL.getD 2 [] := by decide +kernel
theorem nw3 : winRows 3 0 D2 195 1 285 (7 * 3) 7 = winCsL.getD 3 [] := by decide +kernel
theorem nw4 : winRows 3 0 D2 195 1 285 (7 * 4) 7 = winCsL.getD 4 [] := by decide +kernel
theorem nw5 : winRows 3 0 D2 195 1 285 (7 * 5) 7 = winCsL.getD 5 [] := by decide +kernel
theorem nwr : winRows 3 0 D2 195 1 285 (7 * 6) 0 = [] := by decide +kernel
theorem norms_eq : windowNorms 3 0 D2 195 1 42 285 = normsL :=
  (windowNorms_of_chunks D2 195 1 285 7 6 0 (fun i => winCsL.getD i []) _
    (by intro i hi; interval_cases i; exacts [nw0, nw1, nw2, nw3, nw4, nw5]) nwr).trans
    (by decide +kernel)

end ReflectZphi.Data.Cert3.C003
