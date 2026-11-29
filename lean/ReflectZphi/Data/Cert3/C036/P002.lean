import ReflectZphi.Data.Cert3.C036.Base

namespace ReflectZphi.Data.Cert3.C036

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd1_7 : ldCheck G d1_7.U d1_7.ms ldd1_7 = true := by decide +kernel
theorem pre_okd1_7 : subPre G cell1 d1_7 = true := by decide +kernel
theorem subd1_7_0 : subd1_7 [] = true := by decide +kernel
theorem sbd1_7_0 : ∀ q ∈ blkd1_7_0, subd1_7 q = true := by
  unfold blkd1_7_0
  exact List.forall_mem_cons.2 ⟨subd1_7_0, List.forall_mem_nil _⟩
theorem ld_okd1_8 : ldCheck G d1_8.U d1_8.ms ldd1_8 = true := by decide +kernel
theorem pre_okd1_8 : subPre G cell1 d1_8 = true := by decide +kernel
theorem subd1_8_0 : subd1_8 [-2] = true := by decide +kernel
theorem subd1_8_1 : subd1_8 [-1] = true := by decide +kernel
theorem subd1_8_2 : subd1_8 [0] = true := by decide +kernel
theorem subd1_8_3 : subd1_8 [1] = true := by decide +kernel
theorem subd1_8_4 : subd1_8 [2] = true := by decide +kernel
theorem sbd1_8_0 : ∀ q ∈ blkd1_8_0, subd1_8 q = true := by
  unfold blkd1_8_0
  exact List.forall_mem_cons.2 ⟨subd1_8_0, List.forall_mem_cons.2 ⟨subd1_8_1, List.forall_mem_cons.2 ⟨subd1_8_2, List.forall_mem_cons.2 ⟨subd1_8_3, List.forall_mem_cons.2 ⟨subd1_8_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd1_9 : ldCheck G d1_9.U d1_9.ms ldd1_9 = true := by decide +kernel
theorem pre_okd1_9 : subPre G cell1 d1_9 = true := by decide +kernel
theorem subd1_9_0 : subd1_9 [] = true := by decide +kernel
theorem sbd1_9_0 : ∀ q ∈ blkd1_9_0, subd1_9 q = true := by
  unfold blkd1_9_0
  exact List.forall_mem_cons.2 ⟨subd1_9_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C036
