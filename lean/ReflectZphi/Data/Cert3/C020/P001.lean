import ReflectZphi.Data.Cert3.C020.Base

namespace ReflectZphi.Data.Cert3.C020

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd0_8 : ldCheck G d0_8.U d0_8.ms ldd0_8 = true := by decide +kernel
theorem pre_okd0_8 : subPre G cell0 d0_8 = true := by decide +kernel
theorem subd0_8_0 : subd0_8 [] = true := by decide +kernel
theorem sbd0_8_0 : ∀ q ∈ blkd0_8_0, subd0_8 q = true := by
  unfold blkd0_8_0
  exact List.forall_mem_cons.2 ⟨subd0_8_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C020
