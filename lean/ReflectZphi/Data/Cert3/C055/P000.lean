import ReflectZphi.Data.Cert3.C055.Base

namespace ReflectZphi.Data.Cert3.C055

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd0_0 : ldCheck G d0_0.U d0_0.ms ldd0_0 = true := by decide +kernel
theorem pre_okd0_0 : subPre G cell0 d0_0 = true := by decide +kernel
theorem subd0_0_0 : subd0_0 [-2] = true := by decide +kernel
theorem subd0_0_1 : subd0_0 [-1, -4] = true := by decide +kernel
theorem subd0_0_2 : subd0_0 [-1, -3] = true := by decide +kernel
theorem subd0_0_3 : subd0_0 [-1, -2] = true := by decide +kernel
theorem subd0_0_4 : subd0_0 [-1, -1] = true := by decide +kernel
theorem subd0_0_5 : subd0_0 [-1, 0] = true := by decide +kernel
theorem subd0_0_6 : subd0_0 [-1, 1] = true := by decide +kernel
theorem subd0_0_7 : subd0_0 [-1, 2] = true := by decide +kernel
theorem subd0_0_8 : subd0_0 [-1, 3] = true := by decide +kernel
theorem subd0_0_9 : subd0_0 [0, -4] = true := by decide +kernel
theorem subd0_0_10 : subd0_0 [0, -3] = true := by decide +kernel
theorem subd0_0_11 : subd0_0 [0, -2] = true := by decide +kernel
theorem subd0_0_12 : subd0_0 [0, -1] = true := by decide +kernel
theorem subd0_0_13 : subd0_0 [0, 0] = true := by decide +kernel
theorem subd0_0_14 : subd0_0 [0, 1] = true := by decide +kernel
theorem subd0_0_15 : subd0_0 [0, 2] = true := by decide +kernel
theorem subd0_0_16 : subd0_0 [0, 3] = true := by decide +kernel
theorem subd0_0_17 : subd0_0 [1, -4] = true := by decide +kernel
theorem subd0_0_18 : subd0_0 [1, -3] = true := by decide +kernel
theorem subd0_0_19 : subd0_0 [1, -2] = true := by decide +kernel
theorem subd0_0_20 : subd0_0 [1, -1] = true := by decide +kernel
theorem subd0_0_21 : subd0_0 [1, 0] = true := by decide +kernel
theorem subd0_0_22 : subd0_0 [1, 1] = true := by decide +kernel
theorem subd0_0_23 : subd0_0 [1, 2] = true := by decide +kernel
theorem subd0_0_24 : subd0_0 [1, 3] = true := by decide +kernel
theorem subd0_0_25 : subd0_0 [2] = true := by decide +kernel
theorem sbd0_0_0 : ∀ q ∈ blkd0_0_0, subd0_0 q = true := by
  unfold blkd0_0_0
  exact List.forall_mem_cons.2 ⟨subd0_0_0, List.forall_mem_cons.2 ⟨subd0_0_1, List.forall_mem_cons.2 ⟨subd0_0_2, List.forall_mem_cons.2 ⟨subd0_0_3, List.forall_mem_cons.2 ⟨subd0_0_4, List.forall_mem_cons.2 ⟨subd0_0_5, List.forall_mem_cons.2 ⟨subd0_0_6, List.forall_mem_cons.2 ⟨subd0_0_7, List.forall_mem_cons.2 ⟨subd0_0_8, List.forall_mem_cons.2 ⟨subd0_0_9, List.forall_mem_cons.2 ⟨subd0_0_10, List.forall_mem_cons.2 ⟨subd0_0_11, List.forall_mem_cons.2 ⟨subd0_0_12, List.forall_mem_cons.2 ⟨subd0_0_13, List.forall_mem_cons.2 ⟨subd0_0_14, List.forall_mem_cons.2 ⟨subd0_0_15, List.forall_mem_cons.2 ⟨subd0_0_16, List.forall_mem_cons.2 ⟨subd0_0_17, List.forall_mem_cons.2 ⟨subd0_0_18, List.forall_mem_cons.2 ⟨subd0_0_19, List.forall_mem_cons.2 ⟨subd0_0_20, List.forall_mem_cons.2 ⟨subd0_0_21, List.forall_mem_cons.2 ⟨subd0_0_22, List.forall_mem_cons.2 ⟨subd0_0_23, List.forall_mem_cons.2 ⟨subd0_0_24, List.forall_mem_cons.2 ⟨subd0_0_25, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd1_0 : ldCheck G d1_0.U d1_0.ms ldd1_0 = true := by decide +kernel
theorem pre_okd1_0 : subPre G cell1 d1_0 = true := by decide +kernel
theorem subd1_0_0 : subd1_0 [-1] = true := by decide +kernel
theorem subd1_0_1 : subd1_0 [0] = true := by decide +kernel
theorem subd1_0_2 : subd1_0 [1] = true := by decide +kernel
theorem sbd1_0_0 : ∀ q ∈ blkd1_0_0, subd1_0 q = true := by
  unfold blkd1_0_0
  exact List.forall_mem_cons.2 ⟨subd1_0_0, List.forall_mem_cons.2 ⟨subd1_0_1, List.forall_mem_cons.2 ⟨subd1_0_2, List.forall_mem_nil _⟩⟩⟩
theorem ld_okd2_0 : ldCheck G d2_0.U d2_0.ms ldd2_0 = true := by decide +kernel
theorem pre_okd2_0 : subPre G cell2 d2_0 = true := by decide +kernel
theorem subd2_0_0 : subd2_0 [-2] = true := by decide +kernel
theorem subd2_0_1 : subd2_0 [-1, -4] = true := by decide +kernel
theorem subd2_0_2 : subd2_0 [-1, -3] = true := by decide +kernel
theorem subd2_0_3 : subd2_0 [-1, -2] = true := by decide +kernel
theorem subd2_0_4 : subd2_0 [-1, -1] = true := by decide +kernel
theorem subd2_0_5 : subd2_0 [-1, 0] = true := by decide +kernel
theorem subd2_0_6 : subd2_0 [-1, 1] = true := by decide +kernel
theorem subd2_0_7 : subd2_0 [-1, 2] = true := by decide +kernel
theorem subd2_0_8 : subd2_0 [-1, 3] = true := by decide +kernel
theorem subd2_0_9 : subd2_0 [0, -4] = true := by decide +kernel
theorem subd2_0_10 : subd2_0 [0, -3] = true := by decide +kernel
theorem subd2_0_11 : subd2_0 [0, -2] = true := by decide +kernel
theorem subd2_0_12 : subd2_0 [0, -1] = true := by decide +kernel
theorem subd2_0_13 : subd2_0 [0, 0] = true := by decide +kernel
theorem subd2_0_14 : subd2_0 [0, 1] = true := by decide +kernel
theorem subd2_0_15 : subd2_0 [0, 2] = true := by decide +kernel
theorem subd2_0_16 : subd2_0 [0, 3] = true := by decide +kernel
theorem subd2_0_17 : subd2_0 [1, -4] = true := by decide +kernel
theorem subd2_0_18 : subd2_0 [1, -3] = true := by decide +kernel
theorem subd2_0_19 : subd2_0 [1, -2] = true := by decide +kernel
theorem subd2_0_20 : subd2_0 [1, -1] = true := by decide +kernel
theorem subd2_0_21 : subd2_0 [1, 0] = true := by decide +kernel
theorem subd2_0_22 : subd2_0 [1, 1] = true := by decide +kernel
theorem subd2_0_23 : subd2_0 [1, 2] = true := by decide +kernel
theorem subd2_0_24 : subd2_0 [1, 3] = true := by decide +kernel
theorem subd2_0_25 : subd2_0 [2] = true := by decide +kernel
theorem sbd2_0_0 : ∀ q ∈ blkd2_0_0, subd2_0 q = true := by
  unfold blkd2_0_0
  exact List.forall_mem_cons.2 ⟨subd2_0_0, List.forall_mem_cons.2 ⟨subd2_0_1, List.forall_mem_cons.2 ⟨subd2_0_2, List.forall_mem_cons.2 ⟨subd2_0_3, List.forall_mem_cons.2 ⟨subd2_0_4, List.forall_mem_cons.2 ⟨subd2_0_5, List.forall_mem_cons.2 ⟨subd2_0_6, List.forall_mem_cons.2 ⟨subd2_0_7, List.forall_mem_cons.2 ⟨subd2_0_8, List.forall_mem_cons.2 ⟨subd2_0_9, List.forall_mem_cons.2 ⟨subd2_0_10, List.forall_mem_cons.2 ⟨subd2_0_11, List.forall_mem_cons.2 ⟨subd2_0_12, List.forall_mem_cons.2 ⟨subd2_0_13, List.forall_mem_cons.2 ⟨subd2_0_14, List.forall_mem_cons.2 ⟨subd2_0_15, List.forall_mem_cons.2 ⟨subd2_0_16, List.forall_mem_cons.2 ⟨subd2_0_17, List.forall_mem_cons.2 ⟨subd2_0_18, List.forall_mem_cons.2 ⟨subd2_0_19, List.forall_mem_cons.2 ⟨subd2_0_20, List.forall_mem_cons.2 ⟨subd2_0_21, List.forall_mem_cons.2 ⟨subd2_0_22, List.forall_mem_cons.2 ⟨subd2_0_23, List.forall_mem_cons.2 ⟨subd2_0_24, List.forall_mem_cons.2 ⟨subd2_0_25, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd3_0 : ldCheck G d3_0.U d3_0.ms ldd3_0 = true := by decide +kernel
theorem pre_okd3_0 : subPre G cell3 d3_0 = true := by decide +kernel
theorem subd3_0_0 : subd3_0 [-2] = true := by decide +kernel
theorem subd3_0_1 : subd3_0 [-1, -4] = true := by decide +kernel
theorem subd3_0_2 : subd3_0 [-1, -3] = true := by decide +kernel
theorem subd3_0_3 : subd3_0 [-1, -2] = true := by decide +kernel
theorem subd3_0_4 : subd3_0 [-1, -1] = true := by decide +kernel
theorem subd3_0_5 : subd3_0 [-1, 0] = true := by decide +kernel
theorem subd3_0_6 : subd3_0 [-1, 1] = true := by decide +kernel
theorem subd3_0_7 : subd3_0 [-1, 2] = true := by decide +kernel
theorem subd3_0_8 : subd3_0 [-1, 3] = true := by decide +kernel
theorem subd3_0_9 : subd3_0 [0, -4] = true := by decide +kernel
theorem subd3_0_10 : subd3_0 [0, -3] = true := by decide +kernel
theorem subd3_0_11 : subd3_0 [0, -2] = true := by decide +kernel
theorem subd3_0_12 : subd3_0 [0, -1] = true := by decide +kernel
theorem subd3_0_13 : subd3_0 [0, 0] = true := by decide +kernel
theorem subd3_0_14 : subd3_0 [0, 1] = true := by decide +kernel
theorem subd3_0_15 : subd3_0 [0, 2] = true := by decide +kernel
theorem subd3_0_16 : subd3_0 [0, 3] = true := by decide +kernel
theorem subd3_0_17 : subd3_0 [1, -4] = true := by decide +kernel
theorem subd3_0_18 : subd3_0 [1, -3] = true := by decide +kernel
theorem subd3_0_19 : subd3_0 [1, -2] = true := by decide +kernel
theorem subd3_0_20 : subd3_0 [1, -1] = true := by decide +kernel
theorem subd3_0_21 : subd3_0 [1, 0] = true := by decide +kernel
theorem subd3_0_22 : subd3_0 [1, 1] = true := by decide +kernel
theorem subd3_0_23 : subd3_0 [1, 2] = true := by decide +kernel
theorem subd3_0_24 : subd3_0 [1, 3] = true := by decide +kernel
theorem subd3_0_25 : subd3_0 [2] = true := by decide +kernel
theorem sbd3_0_0 : ∀ q ∈ blkd3_0_0, subd3_0 q = true := by
  unfold blkd3_0_0
  exact List.forall_mem_cons.2 ⟨subd3_0_0, List.forall_mem_cons.2 ⟨subd3_0_1, List.forall_mem_cons.2 ⟨subd3_0_2, List.forall_mem_cons.2 ⟨subd3_0_3, List.forall_mem_cons.2 ⟨subd3_0_4, List.forall_mem_cons.2 ⟨subd3_0_5, List.forall_mem_cons.2 ⟨subd3_0_6, List.forall_mem_cons.2 ⟨subd3_0_7, List.forall_mem_cons.2 ⟨subd3_0_8, List.forall_mem_cons.2 ⟨subd3_0_9, List.forall_mem_cons.2 ⟨subd3_0_10, List.forall_mem_cons.2 ⟨subd3_0_11, List.forall_mem_cons.2 ⟨subd3_0_12, List.forall_mem_cons.2 ⟨subd3_0_13, List.forall_mem_cons.2 ⟨subd3_0_14, List.forall_mem_cons.2 ⟨subd3_0_15, List.forall_mem_cons.2 ⟨subd3_0_16, List.forall_mem_cons.2 ⟨subd3_0_17, List.forall_mem_cons.2 ⟨subd3_0_18, List.forall_mem_cons.2 ⟨subd3_0_19, List.forall_mem_cons.2 ⟨subd3_0_20, List.forall_mem_cons.2 ⟨subd3_0_21, List.forall_mem_cons.2 ⟨subd3_0_22, List.forall_mem_cons.2 ⟨subd3_0_23, List.forall_mem_cons.2 ⟨subd3_0_24, List.forall_mem_cons.2 ⟨subd3_0_25, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd4_0 : ldCheck G d4_0.U d4_0.ms ldd4_0 = true := by decide +kernel
theorem pre_okd4_0 : subPre G cell4 d4_0 = true := by decide +kernel
theorem subd4_0_0 : subd4_0 [-1] = true := by decide +kernel
theorem subd4_0_1 : subd4_0 [0] = true := by decide +kernel
theorem subd4_0_2 : subd4_0 [1] = true := by decide +kernel
theorem sbd4_0_0 : ∀ q ∈ blkd4_0_0, subd4_0 q = true := by
  unfold blkd4_0_0
  exact List.forall_mem_cons.2 ⟨subd4_0_0, List.forall_mem_cons.2 ⟨subd4_0_1, List.forall_mem_cons.2 ⟨subd4_0_2, List.forall_mem_nil _⟩⟩⟩

end ReflectZphi.Data.Cert3.C055
