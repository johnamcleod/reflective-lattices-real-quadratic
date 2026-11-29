import ReflectZphi.Data.Cert3.C044.Base

namespace ReflectZphi.Data.Cert3.C044

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem subd3_1_0 : subd3_1 [-2] = true := by decide +kernel
theorem subd3_1_1 : subd3_1 [-1] = true := by decide +kernel
theorem subd3_1_2 : subd3_1 [0] = true := by decide +kernel
theorem subd3_1_3 : subd3_1 [1] = true := by decide +kernel
theorem subd3_1_4 : subd3_1 [2] = true := by decide +kernel
theorem sbd3_1_0 : ∀ q ∈ blkd3_1_0, subd3_1 q = true := by
  unfold blkd3_1_0
  exact List.forall_mem_cons.2 ⟨subd3_1_0, List.forall_mem_cons.2 ⟨subd3_1_1, List.forall_mem_cons.2 ⟨subd3_1_2, List.forall_mem_cons.2 ⟨subd3_1_3, List.forall_mem_cons.2 ⟨subd3_1_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd4_0 : ldCheck G d4_0.U d4_0.ms ldd4_0 = true := by decide +kernel
theorem pre_okd4_0 : subPre G cell4 d4_0 = true := by decide +kernel
theorem subd4_0_0 : subd4_0 [-2] = true := by decide +kernel
theorem subd4_0_1 : subd4_0 [-1, -3] = true := by decide +kernel
theorem subd4_0_2 : subd4_0 [-1, -2] = true := by decide +kernel
theorem subd4_0_3 : subd4_0 [-1, -1] = true := by decide +kernel
theorem subd4_0_4 : subd4_0 [-1, 0] = true := by decide +kernel
theorem subd4_0_5 : subd4_0 [-1, 1] = true := by decide +kernel
theorem subd4_0_6 : subd4_0 [0, -3] = true := by decide +kernel
theorem subd4_0_7 : subd4_0 [0, -2] = true := by decide +kernel
theorem subd4_0_8 : subd4_0 [0, -1] = true := by decide +kernel
theorem subd4_0_9 : subd4_0 [0, 0] = true := by decide +kernel
theorem subd4_0_10 : subd4_0 [0, 1] = true := by decide +kernel
theorem subd4_0_11 : subd4_0 [0, 2] = true := by decide +kernel
theorem subd4_0_12 : subd4_0 [1, -2] = true := by decide +kernel
theorem subd4_0_13 : subd4_0 [1, -1] = true := by decide +kernel
theorem subd4_0_14 : subd4_0 [1, 0] = true := by decide +kernel
theorem subd4_0_15 : subd4_0 [1, 1] = true := by decide +kernel
theorem subd4_0_16 : subd4_0 [1, 2] = true := by decide +kernel
theorem subd4_0_17 : subd4_0 [2] = true := by decide +kernel
theorem sbd4_0_0 : ∀ q ∈ blkd4_0_0, subd4_0 q = true := by
  unfold blkd4_0_0
  exact List.forall_mem_cons.2 ⟨subd4_0_0, List.forall_mem_cons.2 ⟨subd4_0_1, List.forall_mem_cons.2 ⟨subd4_0_2, List.forall_mem_cons.2 ⟨subd4_0_3, List.forall_mem_cons.2 ⟨subd4_0_4, List.forall_mem_cons.2 ⟨subd4_0_5, List.forall_mem_cons.2 ⟨subd4_0_6, List.forall_mem_cons.2 ⟨subd4_0_7, List.forall_mem_cons.2 ⟨subd4_0_8, List.forall_mem_cons.2 ⟨subd4_0_9, List.forall_mem_cons.2 ⟨subd4_0_10, List.forall_mem_cons.2 ⟨subd4_0_11, List.forall_mem_cons.2 ⟨subd4_0_12, List.forall_mem_cons.2 ⟨subd4_0_13, List.forall_mem_cons.2 ⟨subd4_0_14, List.forall_mem_cons.2 ⟨subd4_0_15, List.forall_mem_cons.2 ⟨subd4_0_16, List.forall_mem_cons.2 ⟨subd4_0_17, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd4_1 : ldCheck G d4_1.U d4_1.ms ldd4_1 = true := by decide +kernel
theorem pre_okd4_1 : subPre G cell4 d4_1 = true := by decide +kernel
theorem subd4_1_0 : subd4_1 [] = true := by decide +kernel
theorem sbd4_1_0 : ∀ q ∈ blkd4_1_0, subd4_1 q = true := by
  unfold blkd4_1_0
  exact List.forall_mem_cons.2 ⟨subd4_1_0, List.forall_mem_nil _⟩
theorem ld_okd5_0 : ldCheck G d5_0.U d5_0.ms ldd5_0 = true := by decide +kernel
theorem pre_okd5_0 : subPre G cell5 d5_0 = true := by decide +kernel
theorem subd5_0_0 : subd5_0 [-1] = true := by decide +kernel
theorem subd5_0_1 : subd5_0 [0] = true := by decide +kernel
theorem subd5_0_2 : subd5_0 [1] = true := by decide +kernel
theorem sbd5_0_0 : ∀ q ∈ blkd5_0_0, subd5_0 q = true := by
  unfold blkd5_0_0
  exact List.forall_mem_cons.2 ⟨subd5_0_0, List.forall_mem_cons.2 ⟨subd5_0_1, List.forall_mem_cons.2 ⟨subd5_0_2, List.forall_mem_nil _⟩⟩⟩
theorem ld_okd5_1 : ldCheck G d5_1.U d5_1.ms ldd5_1 = true := by decide +kernel
theorem pre_okd5_1 : subPre G cell5 d5_1 = true := by decide +kernel
theorem subd5_1_0 : subd5_1 [] = true := by decide +kernel
theorem sbd5_1_0 : ∀ q ∈ blkd5_1_0, subd5_1 q = true := by
  unfold blkd5_1_0
  exact List.forall_mem_cons.2 ⟨subd5_1_0, List.forall_mem_nil _⟩
theorem ld_okd6_0 : ldCheck G d6_0.U d6_0.ms ldd6_0 = true := by decide +kernel
theorem pre_okd6_0 : subPre G cell6 d6_0 = true := by decide +kernel
theorem subd6_0_0 : subd6_0 [-3] = true := by decide +kernel
theorem subd6_0_1 : subd6_0 [-2, -3] = true := by decide +kernel
theorem subd6_0_2 : subd6_0 [-2, -2] = true := by decide +kernel
theorem subd6_0_3 : subd6_0 [-2, -1] = true := by decide +kernel
theorem subd6_0_4 : subd6_0 [-2, 0] = true := by decide +kernel
theorem subd6_0_5 : subd6_0 [-2, 1] = true := by decide +kernel
theorem subd6_0_6 : subd6_0 [-2, 2] = true := by decide +kernel
theorem subd6_0_7 : subd6_0 [-2, 3] = true := by decide +kernel
theorem subd6_0_8 : subd6_0 [-1, -4] = true := by decide +kernel
theorem subd6_0_9 : subd6_0 [-1, -3] = true := by decide +kernel
theorem subd6_0_10 : subd6_0 [-1, -2] = true := by decide +kernel
theorem subd6_0_11 : subd6_0 [-1, -1] = true := by decide +kernel
theorem subd6_0_12 : subd6_0 [-1, 0] = true := by decide +kernel
theorem subd6_0_13 : subd6_0 [-1, 1] = true := by decide +kernel
theorem subd6_0_14 : subd6_0 [-1, 2] = true := by decide +kernel
theorem subd6_0_15 : subd6_0 [-1, 3] = true := by decide +kernel
theorem subd6_0_16 : subd6_0 [-1, 4] = true := by decide +kernel
theorem subd6_0_17 : subd6_0 [0, -4] = true := by decide +kernel
theorem subd6_0_18 : subd6_0 [0, -3] = true := by decide +kernel
theorem subd6_0_19 : subd6_0 [0, -2] = true := by decide +kernel
theorem subd6_0_20 : subd6_0 [0, -1] = true := by decide +kernel
theorem subd6_0_21 : subd6_0 [0, 0] = true := by decide +kernel
theorem subd6_0_22 : subd6_0 [0, 1] = true := by decide +kernel
theorem subd6_0_23 : subd6_0 [0, 2] = true := by decide +kernel
theorem subd6_0_24 : subd6_0 [0, 3] = true := by decide +kernel
theorem subd6_0_25 : subd6_0 [1, -5] = true := by decide +kernel
theorem subd6_0_26 : subd6_0 [1, -4] = true := by decide +kernel
theorem subd6_0_27 : subd6_0 [1, -3] = true := by decide +kernel
theorem subd6_0_28 : subd6_0 [1, -2] = true := by decide +kernel
theorem subd6_0_29 : subd6_0 [1, -1] = true := by decide +kernel
theorem subd6_0_30 : subd6_0 [1, 0] = true := by decide +kernel
theorem subd6_0_31 : subd6_0 [1, 1] = true := by decide +kernel
theorem sbd6_0_0 : ∀ q ∈ blkd6_0_0, subd6_0 q = true := by
  unfold blkd6_0_0
  exact List.forall_mem_cons.2 ⟨subd6_0_0, List.forall_mem_cons.2 ⟨subd6_0_1, List.forall_mem_cons.2 ⟨subd6_0_2, List.forall_mem_cons.2 ⟨subd6_0_3, List.forall_mem_cons.2 ⟨subd6_0_4, List.forall_mem_cons.2 ⟨subd6_0_5, List.forall_mem_cons.2 ⟨subd6_0_6, List.forall_mem_cons.2 ⟨subd6_0_7, List.forall_mem_cons.2 ⟨subd6_0_8, List.forall_mem_cons.2 ⟨subd6_0_9, List.forall_mem_cons.2 ⟨subd6_0_10, List.forall_mem_cons.2 ⟨subd6_0_11, List.forall_mem_cons.2 ⟨subd6_0_12, List.forall_mem_cons.2 ⟨subd6_0_13, List.forall_mem_cons.2 ⟨subd6_0_14, List.forall_mem_cons.2 ⟨subd6_0_15, List.forall_mem_cons.2 ⟨subd6_0_16, List.forall_mem_cons.2 ⟨subd6_0_17, List.forall_mem_cons.2 ⟨subd6_0_18, List.forall_mem_cons.2 ⟨subd6_0_19, List.forall_mem_cons.2 ⟨subd6_0_20, List.forall_mem_cons.2 ⟨subd6_0_21, List.forall_mem_cons.2 ⟨subd6_0_22, List.forall_mem_cons.2 ⟨subd6_0_23, List.forall_mem_cons.2 ⟨subd6_0_24, List.forall_mem_cons.2 ⟨subd6_0_25, List.forall_mem_cons.2 ⟨subd6_0_26, List.forall_mem_cons.2 ⟨subd6_0_27, List.forall_mem_cons.2 ⟨subd6_0_28, List.forall_mem_cons.2 ⟨subd6_0_29, List.forall_mem_cons.2 ⟨subd6_0_30, List.forall_mem_cons.2 ⟨subd6_0_31, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd6_0_32 : subd6_0 [1, 2] = true := by decide +kernel
theorem subd6_0_33 : subd6_0 [1, 3] = true := by decide +kernel
theorem subd6_0_34 : subd6_0 [2, -4] = true := by decide +kernel
theorem subd6_0_35 : subd6_0 [2, -3] = true := by decide +kernel
theorem subd6_0_36 : subd6_0 [2, -2] = true := by decide +kernel
theorem subd6_0_37 : subd6_0 [2, -1] = true := by decide +kernel
theorem subd6_0_38 : subd6_0 [2, 0] = true := by decide +kernel
theorem subd6_0_39 : subd6_0 [2, 1] = true := by decide +kernel
theorem subd6_0_40 : subd6_0 [2, 2] = true := by decide +kernel
theorem subd6_0_41 : subd6_0 [3] = true := by decide +kernel
theorem sbd6_0_1 : ∀ q ∈ blkd6_0_1, subd6_0 q = true := by
  unfold blkd6_0_1
  exact List.forall_mem_cons.2 ⟨subd6_0_32, List.forall_mem_cons.2 ⟨subd6_0_33, List.forall_mem_cons.2 ⟨subd6_0_34, List.forall_mem_cons.2 ⟨subd6_0_35, List.forall_mem_cons.2 ⟨subd6_0_36, List.forall_mem_cons.2 ⟨subd6_0_37, List.forall_mem_cons.2 ⟨subd6_0_38, List.forall_mem_cons.2 ⟨subd6_0_39, List.forall_mem_cons.2 ⟨subd6_0_40, List.forall_mem_cons.2 ⟨subd6_0_41, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd6_1 : ldCheck G d6_1.U d6_1.ms ldd6_1 = true := by decide +kernel
theorem pre_okd6_1 : subPre G cell6 d6_1 = true := by decide +kernel
theorem subd6_1_0 : subd6_1 [-2] = true := by decide +kernel
theorem subd6_1_1 : subd6_1 [-1] = true := by decide +kernel
theorem subd6_1_2 : subd6_1 [0] = true := by decide +kernel
theorem subd6_1_3 : subd6_1 [1] = true := by decide +kernel
theorem subd6_1_4 : subd6_1 [2] = true := by decide +kernel
theorem sbd6_1_0 : ∀ q ∈ blkd6_1_0, subd6_1 q = true := by
  unfold blkd6_1_0
  exact List.forall_mem_cons.2 ⟨subd6_1_0, List.forall_mem_cons.2 ⟨subd6_1_1, List.forall_mem_cons.2 ⟨subd6_1_2, List.forall_mem_cons.2 ⟨subd6_1_3, List.forall_mem_cons.2 ⟨subd6_1_4, List.forall_mem_nil _⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C044
