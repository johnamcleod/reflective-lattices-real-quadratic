import ReflectZphi.Data.Cert3.C055.Base

namespace ReflectZphi.Data.Cert3.C055

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

def winCsL : List (List OK) := [[⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨5, 1⟩, ⟨4, 2⟩, ⟨7, 4⟩, ⟨13, 7⟩, ⟨14, 8⟩], []]
theorem nw0 : winRows 3 0 D2 195 1 186 (10 * 0) 10 = winCsL.getD 0 [] := by decide +kernel
theorem nw1 : winRows 3 0 D2 195 1 186 (10 * 1) 10 = winCsL.getD 1 [] := by decide +kernel
theorem nwr : winRows 3 0 D2 195 1 186 (10 * 2) 7 = [] := by decide +kernel
theorem norms_eq : windowNorms 3 0 D2 195 1 27 186 = normsL :=
  (windowNorms_of_chunks D2 195 1 186 10 2 7 (fun i => winCsL.getD i []) _
    (by intro i hi; interval_cases i; exacts [nw0, nw1]) nwr).trans
    (by decide +kernel)

end ReflectZphi.Data.Cert3.C055
