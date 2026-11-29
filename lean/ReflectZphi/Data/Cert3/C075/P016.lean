import ReflectZphi.Data.Cert3.C075.Base

namespace ReflectZphi.Data.Cert3.C075

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd9_13 : ldCheck G d9_13.U d9_13.ms ldd9_13 = true := by decide +kernel
theorem pre_okd9_13 : subPre G cell9 d9_13 = true := by decide +kernel
theorem subd9_13_0 : subd9_13 [-2] = true := by decide +kernel
theorem subd9_13_1 : subd9_13 [-1] = true := by decide +kernel
theorem subd9_13_2 : subd9_13 [0] = true := by decide +kernel
theorem subd9_13_3 : subd9_13 [1] = true := by decide +kernel
theorem subd9_13_4 : subd9_13 [2] = true := by decide +kernel
theorem sbd9_13_0 : ∀ q ∈ blkd9_13_0, subd9_13 q = true := by
  unfold blkd9_13_0
  exact List.forall_mem_cons.2 ⟨subd9_13_0, List.forall_mem_cons.2 ⟨subd9_13_1, List.forall_mem_cons.2 ⟨subd9_13_2, List.forall_mem_cons.2 ⟨subd9_13_3, List.forall_mem_cons.2 ⟨subd9_13_4, List.forall_mem_nil _⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C075
