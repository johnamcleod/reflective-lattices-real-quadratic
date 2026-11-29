import ReflectZphi.Data.Cert3.C030.Base

namespace ReflectZphi.Data.Cert3.C030

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd0_0 : ldCheck G d0_0.U d0_0.ms ldd0_0 = true := by decide +kernel
theorem pre_okd0_0 : subPre G cell0 d0_0 = true := by decide +kernel
theorem subd0_0_0 : subd0_0 [] = true := by decide +kernel
theorem sbd0_0_0 : ∀ q ∈ blkd0_0_0, subd0_0 q = true := by
  unfold blkd0_0_0
  exact List.forall_mem_cons.2 ⟨subd0_0_0, List.forall_mem_nil _⟩
theorem ld_okd0_1 : ldCheck G d0_1.U d0_1.ms ldd0_1 = true := by decide +kernel
theorem pre_okd0_1 : subPre G cell0 d0_1 = true := by decide +kernel
theorem subd0_1_0 : subd0_1 [-2] = true := by decide +kernel
theorem subd0_1_1 : subd0_1 [-1] = true := by decide +kernel
theorem subd0_1_2 : subd0_1 [0] = true := by decide +kernel
theorem subd0_1_3 : subd0_1 [1] = true := by decide +kernel
theorem subd0_1_4 : subd0_1 [2] = true := by decide +kernel
theorem sbd0_1_0 : ∀ q ∈ blkd0_1_0, subd0_1 q = true := by
  unfold blkd0_1_0
  exact List.forall_mem_cons.2 ⟨subd0_1_0, List.forall_mem_cons.2 ⟨subd0_1_1, List.forall_mem_cons.2 ⟨subd0_1_2, List.forall_mem_cons.2 ⟨subd0_1_3, List.forall_mem_cons.2 ⟨subd0_1_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd0_2 : ldCheck G d0_2.U d0_2.ms ldd0_2 = true := by decide +kernel
theorem pre_okd0_2 : subPre G cell0 d0_2 = true := by decide +kernel
theorem subd0_2_0 : subd0_2 [] = true := by decide +kernel
theorem sbd0_2_0 : ∀ q ∈ blkd0_2_0, subd0_2 q = true := by
  unfold blkd0_2_0
  exact List.forall_mem_cons.2 ⟨subd0_2_0, List.forall_mem_nil _⟩
theorem ld_okd0_3 : ldCheck G d0_3.U d0_3.ms ldd0_3 = true := by decide +kernel
theorem pre_okd0_3 : subPre G cell0 d0_3 = true := by decide +kernel
theorem subd0_3_0 : subd0_3 [] = true := by decide +kernel
theorem sbd0_3_0 : ∀ q ∈ blkd0_3_0, subd0_3 q = true := by
  unfold blkd0_3_0
  exact List.forall_mem_cons.2 ⟨subd0_3_0, List.forall_mem_nil _⟩
theorem ld_okd0_4 : ldCheck G d0_4.U d0_4.ms ldd0_4 = true := by decide +kernel
theorem pre_okd0_4 : subPre G cell0 d0_4 = true := by decide +kernel
theorem subd0_4_0 : subd0_4 [-2] = true := by decide +kernel
theorem subd0_4_1 : subd0_4 [-1, -3] = true := by decide +kernel
theorem subd0_4_2 : subd0_4 [-1, -2] = true := by decide +kernel
theorem subd0_4_3 : subd0_4 [-1, -1] = true := by decide +kernel
theorem subd0_4_4 : subd0_4 [-1, 0] = true := by decide +kernel
theorem subd0_4_5 : subd0_4 [-1, 1] = true := by decide +kernel
theorem subd0_4_6 : subd0_4 [-1, 2] = true := by decide +kernel
theorem subd0_4_7 : subd0_4 [-1, 3] = true := by decide +kernel
theorem subd0_4_8 : subd0_4 [0, -4] = true := by decide +kernel
theorem subd0_4_9 : subd0_4 [0, -3] = true := by decide +kernel
theorem subd0_4_10 : subd0_4 [0, -2] = true := by decide +kernel
theorem subd0_4_11 : subd0_4 [0, -1] = true := by decide +kernel
theorem subd0_4_12 : subd0_4 [0, 0] = true := by decide +kernel
theorem subd0_4_13 : subd0_4 [0, 1] = true := by decide +kernel
theorem subd0_4_14 : subd0_4 [0, 2] = true := by decide +kernel
theorem subd0_4_15 : subd0_4 [0, 3] = true := by decide +kernel
theorem subd0_4_16 : subd0_4 [1, -4] = true := by decide +kernel
theorem subd0_4_17 : subd0_4 [1, -3] = true := by decide +kernel
theorem subd0_4_18 : subd0_4 [1, -2] = true := by decide +kernel
theorem subd0_4_19 : subd0_4 [1, -1] = true := by decide +kernel
theorem subd0_4_20 : subd0_4 [1, 0] = true := by decide +kernel
theorem subd0_4_21 : subd0_4 [1, 1] = true := by decide +kernel
theorem subd0_4_22 : subd0_4 [1, 2] = true := by decide +kernel
theorem subd0_4_23 : subd0_4 [2] = true := by decide +kernel
theorem sbd0_4_0 : ∀ q ∈ blkd0_4_0, subd0_4 q = true := by
  unfold blkd0_4_0
  exact List.forall_mem_cons.2 ⟨subd0_4_0, List.forall_mem_cons.2 ⟨subd0_4_1, List.forall_mem_cons.2 ⟨subd0_4_2, List.forall_mem_cons.2 ⟨subd0_4_3, List.forall_mem_cons.2 ⟨subd0_4_4, List.forall_mem_cons.2 ⟨subd0_4_5, List.forall_mem_cons.2 ⟨subd0_4_6, List.forall_mem_cons.2 ⟨subd0_4_7, List.forall_mem_cons.2 ⟨subd0_4_8, List.forall_mem_cons.2 ⟨subd0_4_9, List.forall_mem_cons.2 ⟨subd0_4_10, List.forall_mem_cons.2 ⟨subd0_4_11, List.forall_mem_cons.2 ⟨subd0_4_12, List.forall_mem_cons.2 ⟨subd0_4_13, List.forall_mem_cons.2 ⟨subd0_4_14, List.forall_mem_cons.2 ⟨subd0_4_15, List.forall_mem_cons.2 ⟨subd0_4_16, List.forall_mem_cons.2 ⟨subd0_4_17, List.forall_mem_cons.2 ⟨subd0_4_18, List.forall_mem_cons.2 ⟨subd0_4_19, List.forall_mem_cons.2 ⟨subd0_4_20, List.forall_mem_cons.2 ⟨subd0_4_21, List.forall_mem_cons.2 ⟨subd0_4_22, List.forall_mem_cons.2 ⟨subd0_4_23, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd1_0 : ldCheck G d1_0.U d1_0.ms ldd1_0 = true := by decide +kernel
theorem pre_okd1_0 : subPre G cell1 d1_0 = true := by decide +kernel
theorem subd1_0_0 : subd1_0 [] = true := by decide +kernel
theorem sbd1_0_0 : ∀ q ∈ blkd1_0_0, subd1_0 q = true := by
  unfold blkd1_0_0
  exact List.forall_mem_cons.2 ⟨subd1_0_0, List.forall_mem_nil _⟩
theorem ld_okd1_1 : ldCheck G d1_1.U d1_1.ms ldd1_1 = true := by decide +kernel
theorem pre_okd1_1 : subPre G cell1 d1_1 = true := by decide +kernel
theorem subd1_1_0 : subd1_1 [] = true := by decide +kernel
theorem sbd1_1_0 : ∀ q ∈ blkd1_1_0, subd1_1 q = true := by
  unfold blkd1_1_0
  exact List.forall_mem_cons.2 ⟨subd1_1_0, List.forall_mem_nil _⟩
theorem ld_okd1_2 : ldCheck G d1_2.U d1_2.ms ldd1_2 = true := by decide +kernel
theorem pre_okd1_2 : subPre G cell1 d1_2 = true := by decide +kernel
theorem subd1_2_0 : subd1_2 [] = true := by decide +kernel
theorem sbd1_2_0 : ∀ q ∈ blkd1_2_0, subd1_2 q = true := by
  unfold blkd1_2_0
  exact List.forall_mem_cons.2 ⟨subd1_2_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C030
