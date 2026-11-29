import ReflectZphi.Data.Cert3.C032.Base

namespace ReflectZphi.Data.Cert3.C032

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
theorem subd0_1_0 : subd0_1 [] = true := by decide +kernel
theorem sbd0_1_0 : ∀ q ∈ blkd0_1_0, subd0_1 q = true := by
  unfold blkd0_1_0
  exact List.forall_mem_cons.2 ⟨subd0_1_0, List.forall_mem_nil _⟩
theorem ld_okd0_2 : ldCheck G d0_2.U d0_2.ms ldd0_2 = true := by decide +kernel
theorem pre_okd0_2 : subPre G cell0 d0_2 = true := by decide +kernel
theorem subd0_2_0 : subd0_2 [-1] = true := by decide +kernel
theorem subd0_2_1 : subd0_2 [0] = true := by decide +kernel
theorem subd0_2_2 : subd0_2 [1] = true := by decide +kernel
theorem sbd0_2_0 : ∀ q ∈ blkd0_2_0, subd0_2 q = true := by
  unfold blkd0_2_0
  exact List.forall_mem_cons.2 ⟨subd0_2_0, List.forall_mem_cons.2 ⟨subd0_2_1, List.forall_mem_cons.2 ⟨subd0_2_2, List.forall_mem_nil _⟩⟩⟩
theorem ld_okd0_3 : ldCheck G d0_3.U d0_3.ms ldd0_3 = true := by decide +kernel
theorem pre_okd0_3 : subPre G cell0 d0_3 = true := by decide +kernel
theorem subd0_3_0 : subd0_3 [-2] = true := by decide +kernel
theorem subd0_3_1 : subd0_3 [-1, -4] = true := by decide +kernel
theorem subd0_3_2 : subd0_3 [-1, -3] = true := by decide +kernel
theorem subd0_3_3 : subd0_3 [-1, -2] = true := by decide +kernel
theorem subd0_3_4 : subd0_3 [-1, -1] = true := by decide +kernel
theorem subd0_3_5 : subd0_3 [-1, 0] = true := by decide +kernel
theorem subd0_3_6 : subd0_3 [-1, 1] = true := by decide +kernel
theorem subd0_3_7 : subd0_3 [-1, 2] = true := by decide +kernel
theorem subd0_3_8 : subd0_3 [-1, 3] = true := by decide +kernel
theorem subd0_3_9 : subd0_3 [0, -4] = true := by decide +kernel
theorem subd0_3_10 : subd0_3 [0, -3] = true := by decide +kernel
theorem subd0_3_11 : subd0_3 [0, -2] = true := by decide +kernel
theorem subd0_3_12 : subd0_3 [0, -1] = true := by decide +kernel
theorem subd0_3_13 : subd0_3 [0, 0] = true := by decide +kernel
theorem subd0_3_14 : subd0_3 [0, 1] = true := by decide +kernel
theorem subd0_3_15 : subd0_3 [0, 2] = true := by decide +kernel
theorem subd0_3_16 : subd0_3 [0, 3] = true := by decide +kernel
theorem subd0_3_17 : subd0_3 [1, -4] = true := by decide +kernel
theorem subd0_3_18 : subd0_3 [1, -3] = true := by decide +kernel
theorem subd0_3_19 : subd0_3 [1, -2] = true := by decide +kernel
theorem subd0_3_20 : subd0_3 [1, -1] = true := by decide +kernel
theorem subd0_3_21 : subd0_3 [1, 0] = true := by decide +kernel
theorem subd0_3_22 : subd0_3 [1, 1] = true := by decide +kernel
theorem subd0_3_23 : subd0_3 [1, 2] = true := by decide +kernel
theorem subd0_3_24 : subd0_3 [1, 3] = true := by decide +kernel
theorem subd0_3_25 : subd0_3 [2] = true := by decide +kernel
theorem sbd0_3_0 : ∀ q ∈ blkd0_3_0, subd0_3 q = true := by
  unfold blkd0_3_0
  exact List.forall_mem_cons.2 ⟨subd0_3_0, List.forall_mem_cons.2 ⟨subd0_3_1, List.forall_mem_cons.2 ⟨subd0_3_2, List.forall_mem_cons.2 ⟨subd0_3_3, List.forall_mem_cons.2 ⟨subd0_3_4, List.forall_mem_cons.2 ⟨subd0_3_5, List.forall_mem_cons.2 ⟨subd0_3_6, List.forall_mem_cons.2 ⟨subd0_3_7, List.forall_mem_cons.2 ⟨subd0_3_8, List.forall_mem_cons.2 ⟨subd0_3_9, List.forall_mem_cons.2 ⟨subd0_3_10, List.forall_mem_cons.2 ⟨subd0_3_11, List.forall_mem_cons.2 ⟨subd0_3_12, List.forall_mem_cons.2 ⟨subd0_3_13, List.forall_mem_cons.2 ⟨subd0_3_14, List.forall_mem_cons.2 ⟨subd0_3_15, List.forall_mem_cons.2 ⟨subd0_3_16, List.forall_mem_cons.2 ⟨subd0_3_17, List.forall_mem_cons.2 ⟨subd0_3_18, List.forall_mem_cons.2 ⟨subd0_3_19, List.forall_mem_cons.2 ⟨subd0_3_20, List.forall_mem_cons.2 ⟨subd0_3_21, List.forall_mem_cons.2 ⟨subd0_3_22, List.forall_mem_cons.2 ⟨subd0_3_23, List.forall_mem_cons.2 ⟨subd0_3_24, List.forall_mem_cons.2 ⟨subd0_3_25, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
theorem ld_okd1_3 : ldCheck G d1_3.U d1_3.ms ldd1_3 = true := by decide +kernel
theorem pre_okd1_3 : subPre G cell1 d1_3 = true := by decide +kernel
theorem subd1_3_0 : subd1_3 [-2] = true := by decide +kernel
theorem subd1_3_1 : subd1_3 [-1] = true := by decide +kernel
theorem subd1_3_2 : subd1_3 [0] = true := by decide +kernel
theorem subd1_3_3 : subd1_3 [1] = true := by decide +kernel
theorem subd1_3_4 : subd1_3 [2] = true := by decide +kernel
theorem sbd1_3_0 : ∀ q ∈ blkd1_3_0, subd1_3 q = true := by
  unfold blkd1_3_0
  exact List.forall_mem_cons.2 ⟨subd1_3_0, List.forall_mem_cons.2 ⟨subd1_3_1, List.forall_mem_cons.2 ⟨subd1_3_2, List.forall_mem_cons.2 ⟨subd1_3_3, List.forall_mem_cons.2 ⟨subd1_3_4, List.forall_mem_nil _⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C032
