import ReflectZphi.Data.Cert3.C029.Base

namespace ReflectZphi.Data.Cert3.C029

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd1_1 : ldCheck G d1_1.U d1_1.ms ldd1_1 = true := by decide +kernel
theorem pre_okd1_1 : subPre G cell1 d1_1 = true := by decide +kernel
theorem subd1_1_0 : subd1_1 [] = true := by decide +kernel
theorem sbd1_1_0 : ∀ q ∈ blkd1_1_0, subd1_1 q = true := by
  unfold blkd1_1_0
  exact List.forall_mem_cons.2 ⟨subd1_1_0, List.forall_mem_nil _⟩
theorem ld_okd1_2 : ldCheck G d1_2.U d1_2.ms ldd1_2 = true := by decide +kernel
theorem pre_okd1_2 : subPre G cell1 d1_2 = true := by decide +kernel
theorem subd1_2_0 : subd1_2 [-2] = true := by decide +kernel
theorem subd1_2_1 : subd1_2 [-1] = true := by decide +kernel
theorem subd1_2_2 : subd1_2 [0] = true := by decide +kernel
theorem subd1_2_3 : subd1_2 [1] = true := by decide +kernel
theorem subd1_2_4 : subd1_2 [2] = true := by decide +kernel
theorem sbd1_2_0 : ∀ q ∈ blkd1_2_0, subd1_2 q = true := by
  unfold blkd1_2_0
  exact List.forall_mem_cons.2 ⟨subd1_2_0, List.forall_mem_cons.2 ⟨subd1_2_1, List.forall_mem_cons.2 ⟨subd1_2_2, List.forall_mem_cons.2 ⟨subd1_2_3, List.forall_mem_cons.2 ⟨subd1_2_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd1_3 : ldCheck G d1_3.U d1_3.ms ldd1_3 = true := by decide +kernel
theorem pre_okd1_3 : subPre G cell1 d1_3 = true := by decide +kernel
theorem subd1_3_0 : subd1_3 [] = true := by decide +kernel
theorem sbd1_3_0 : ∀ q ∈ blkd1_3_0, subd1_3 q = true := by
  unfold blkd1_3_0
  exact List.forall_mem_cons.2 ⟨subd1_3_0, List.forall_mem_nil _⟩
theorem ld_okd1_4 : ldCheck G d1_4.U d1_4.ms ldd1_4 = true := by decide +kernel
theorem pre_okd1_4 : subPre G cell1 d1_4 = true := by decide +kernel
theorem subd1_4_0 : subd1_4 [] = true := by decide +kernel
theorem sbd1_4_0 : ∀ q ∈ blkd1_4_0, subd1_4 q = true := by
  unfold blkd1_4_0
  exact List.forall_mem_cons.2 ⟨subd1_4_0, List.forall_mem_nil _⟩
theorem ld_okd1_5 : ldCheck G d1_5.U d1_5.ms ldd1_5 = true := by decide +kernel
theorem pre_okd1_5 : subPre G cell1 d1_5 = true := by decide +kernel
theorem subd1_5_0 : subd1_5 [] = true := by decide +kernel
theorem sbd1_5_0 : ∀ q ∈ blkd1_5_0, subd1_5 q = true := by
  unfold blkd1_5_0
  exact List.forall_mem_cons.2 ⟨subd1_5_0, List.forall_mem_nil _⟩
theorem ld_okd1_6 : ldCheck G d1_6.U d1_6.ms ldd1_6 = true := by decide +kernel
theorem pre_okd1_6 : subPre G cell1 d1_6 = true := by decide +kernel
theorem subd1_6_0 : subd1_6 [-2] = true := by decide +kernel
theorem subd1_6_1 : subd1_6 [-1, -2] = true := by decide +kernel
theorem subd1_6_2 : subd1_6 [-1, -1] = true := by decide +kernel
theorem subd1_6_3 : subd1_6 [-1, 0] = true := by decide +kernel
theorem subd1_6_4 : subd1_6 [-1, 1] = true := by decide +kernel
theorem subd1_6_5 : subd1_6 [-1, 2] = true := by decide +kernel
theorem subd1_6_6 : subd1_6 [0, -3] = true := by decide +kernel
theorem subd1_6_7 : subd1_6 [0, -2] = true := by decide +kernel
theorem subd1_6_8 : subd1_6 [0, -1] = true := by decide +kernel
theorem subd1_6_9 : subd1_6 [0, 0] = true := by decide +kernel
theorem subd1_6_10 : subd1_6 [0, 1] = true := by decide +kernel
theorem subd1_6_11 : subd1_6 [0, 2] = true := by decide +kernel
theorem subd1_6_12 : subd1_6 [1, -3] = true := by decide +kernel
theorem subd1_6_13 : subd1_6 [1, -2] = true := by decide +kernel
theorem subd1_6_14 : subd1_6 [1, -1] = true := by decide +kernel
theorem subd1_6_15 : subd1_6 [1, 0] = true := by decide +kernel
theorem subd1_6_16 : subd1_6 [1, 1] = true := by decide +kernel
theorem subd1_6_17 : subd1_6 [2] = true := by decide +kernel
theorem sbd1_6_0 : ∀ q ∈ blkd1_6_0, subd1_6 q = true := by
  unfold blkd1_6_0
  exact List.forall_mem_cons.2 ⟨subd1_6_0, List.forall_mem_cons.2 ⟨subd1_6_1, List.forall_mem_cons.2 ⟨subd1_6_2, List.forall_mem_cons.2 ⟨subd1_6_3, List.forall_mem_cons.2 ⟨subd1_6_4, List.forall_mem_cons.2 ⟨subd1_6_5, List.forall_mem_cons.2 ⟨subd1_6_6, List.forall_mem_cons.2 ⟨subd1_6_7, List.forall_mem_cons.2 ⟨subd1_6_8, List.forall_mem_cons.2 ⟨subd1_6_9, List.forall_mem_cons.2 ⟨subd1_6_10, List.forall_mem_cons.2 ⟨subd1_6_11, List.forall_mem_cons.2 ⟨subd1_6_12, List.forall_mem_cons.2 ⟨subd1_6_13, List.forall_mem_cons.2 ⟨subd1_6_14, List.forall_mem_cons.2 ⟨subd1_6_15, List.forall_mem_cons.2 ⟨subd1_6_16, List.forall_mem_cons.2 ⟨subd1_6_17, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C029
