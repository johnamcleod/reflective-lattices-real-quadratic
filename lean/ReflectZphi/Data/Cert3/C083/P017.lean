import ReflectZphi.Data.Cert3.C083.Base

namespace ReflectZphi.Data.Cert3.C083

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd13_8 : ldCheck G d13_8.U d13_8.ms ldd13_8 = true := by decide +kernel
theorem pre_okd13_8 : subPre G cell13 d13_8 = true := by decide +kernel
theorem subd13_8_0 : subd13_8 [] = true := by decide +kernel
theorem sbd13_8_0 : ∀ q ∈ blkd13_8_0, subd13_8 q = true := by
  unfold blkd13_8_0
  exact List.forall_mem_cons.2 ⟨subd13_8_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C083
