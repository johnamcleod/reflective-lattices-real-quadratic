import ReflectZphi.Data.Cert3.C009.Base

namespace ReflectZphi.Data.Cert3.C009

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

def winCsL : List (List OK) := [[⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 2⟩, ⟨6, 3⟩, ⟨9, 3⟩, ⟨7, 4⟩, ⟨9, 5⟩], [⟨12, 6⟩, ⟨14, 8⟩], [⟨21, 12⟩, ⟨27, 15⟩], [], [⟨42, 24⟩], [], []]
theorem nw0 : winRows 3 0 D2 195 1 291 (6 * 0) 6 = winCsL.getD 0 [] := by decide +kernel
theorem nw1 : winRows 3 0 D2 195 1 291 (6 * 1) 6 = winCsL.getD 1 [] := by decide +kernel
theorem nw2 : winRows 3 0 D2 195 1 291 (6 * 2) 6 = winCsL.getD 2 [] := by decide +kernel
theorem nw3 : winRows 3 0 D2 195 1 291 (6 * 3) 6 = winCsL.getD 3 [] := by decide +kernel
theorem nw4 : winRows 3 0 D2 195 1 291 (6 * 4) 6 = winCsL.getD 4 [] := by decide +kernel
theorem nw5 : winRows 3 0 D2 195 1 291 (6 * 5) 6 = winCsL.getD 5 [] := by decide +kernel
theorem nw6 : winRows 3 0 D2 195 1 291 (6 * 6) 6 = winCsL.getD 6 [] := by decide +kernel
theorem nwr : winRows 3 0 D2 195 1 291 (6 * 7) 0 = [] := by decide +kernel
theorem norms_eq : windowNorms 3 0 D2 195 1 42 291 = normsL :=
  (windowNorms_of_chunks D2 195 1 291 6 7 0 (fun i => winCsL.getD i []) _
    (by intro i hi; interval_cases i; exacts [nw0, nw1, nw2, nw3, nw4, nw5, nw6]) nwr).trans
    (by decide +kernel)

end ReflectZphi.Data.Cert3.C009
