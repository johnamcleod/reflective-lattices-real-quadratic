import ReflectZphi.Data.Cert3.C083.Base

namespace ReflectZphi.Data.Cert3.C083

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem subd7_2_32 : subd7_2 [0, 3] = true := by decide +kernel
theorem subd7_2_33 : subd7_2 [0, 4] = true := by decide +kernel
theorem subd7_2_34 : subd7_2 [1, -4] = true := by decide +kernel
theorem subd7_2_35 : subd7_2 [1, -3] = true := by decide +kernel
theorem subd7_2_36 : subd7_2 [1, -2] = true := by decide +kernel
theorem subd7_2_37 : subd7_2 [1, -1] = true := by decide +kernel
theorem subd7_2_38 : subd7_2 [1, 0] = true := by decide +kernel
theorem subd7_2_39 : subd7_2 [1, 1] = true := by decide +kernel
theorem subd7_2_40 : subd7_2 [1, 2] = true := by decide +kernel
theorem subd7_2_41 : subd7_2 [1, 3] = true := by decide +kernel
theorem subd7_2_42 : subd7_2 [1, 4] = true := by decide +kernel
theorem subd7_2_43 : subd7_2 [2, -4] = true := by decide +kernel
theorem subd7_2_44 : subd7_2 [2, -3] = true := by decide +kernel
theorem subd7_2_45 : subd7_2 [2, -2] = true := by decide +kernel
theorem subd7_2_46 : subd7_2 [2, -1] = true := by decide +kernel
theorem subd7_2_47 : subd7_2 [2, 0] = true := by decide +kernel
theorem subd7_2_48 : subd7_2 [2, 1] = true := by decide +kernel
theorem subd7_2_49 : subd7_2 [2, 2] = true := by decide +kernel
theorem subd7_2_50 : subd7_2 [2, 3] = true := by decide +kernel
theorem subd7_2_51 : subd7_2 [3, -3] = true := by decide +kernel
theorem subd7_2_52 : subd7_2 [3, -2] = true := by decide +kernel
theorem subd7_2_53 : subd7_2 [3, -1] = true := by decide +kernel
theorem subd7_2_54 : subd7_2 [3, 0] = true := by decide +kernel
theorem subd7_2_55 : subd7_2 [3, 1] = true := by decide +kernel
theorem subd7_2_56 : subd7_2 [3, 2] = true := by decide +kernel
theorem subd7_2_57 : subd7_2 [3, 3] = true := by decide +kernel
theorem sbd7_2_1 : ∀ q ∈ blkd7_2_1, subd7_2 q = true := by
  unfold blkd7_2_1
  exact List.forall_mem_cons.2 ⟨subd7_2_32, List.forall_mem_cons.2 ⟨subd7_2_33, List.forall_mem_cons.2 ⟨subd7_2_34, List.forall_mem_cons.2 ⟨subd7_2_35, List.forall_mem_cons.2 ⟨subd7_2_36, List.forall_mem_cons.2 ⟨subd7_2_37, List.forall_mem_cons.2 ⟨subd7_2_38, List.forall_mem_cons.2 ⟨subd7_2_39, List.forall_mem_cons.2 ⟨subd7_2_40, List.forall_mem_cons.2 ⟨subd7_2_41, List.forall_mem_cons.2 ⟨subd7_2_42, List.forall_mem_cons.2 ⟨subd7_2_43, List.forall_mem_cons.2 ⟨subd7_2_44, List.forall_mem_cons.2 ⟨subd7_2_45, List.forall_mem_cons.2 ⟨subd7_2_46, List.forall_mem_cons.2 ⟨subd7_2_47, List.forall_mem_cons.2 ⟨subd7_2_48, List.forall_mem_cons.2 ⟨subd7_2_49, List.forall_mem_cons.2 ⟨subd7_2_50, List.forall_mem_cons.2 ⟨subd7_2_51, List.forall_mem_cons.2 ⟨subd7_2_52, List.forall_mem_cons.2 ⟨subd7_2_53, List.forall_mem_cons.2 ⟨subd7_2_54, List.forall_mem_cons.2 ⟨subd7_2_55, List.forall_mem_cons.2 ⟨subd7_2_56, List.forall_mem_cons.2 ⟨subd7_2_57, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd7_3 : ldCheck G d7_3.U d7_3.ms ldd7_3 = true := by decide +kernel
theorem pre_okd7_3 : subPre G cell7 d7_3 = true := by decide +kernel
theorem subd7_3_0 : subd7_3 [-2] = true := by decide +kernel
theorem subd7_3_1 : subd7_3 [-1, -3] = true := by decide +kernel
theorem subd7_3_2 : subd7_3 [-1, -2] = true := by decide +kernel
theorem subd7_3_3 : subd7_3 [-1, -1] = true := by decide +kernel
theorem subd7_3_4 : subd7_3 [-1, 0] = true := by decide +kernel
theorem subd7_3_5 : subd7_3 [-1, 1] = true := by decide +kernel
theorem subd7_3_6 : subd7_3 [-1, 2] = true := by decide +kernel
theorem subd7_3_7 : subd7_3 [-1, 3] = true := by decide +kernel
theorem subd7_3_8 : subd7_3 [0, -3] = true := by decide +kernel
theorem subd7_3_9 : subd7_3 [0, -2] = true := by decide +kernel
theorem subd7_3_10 : subd7_3 [0, -1] = true := by decide +kernel
theorem subd7_3_11 : subd7_3 [0, 0] = true := by decide +kernel
theorem subd7_3_12 : subd7_3 [0, 1] = true := by decide +kernel
theorem subd7_3_13 : subd7_3 [0, 2] = true := by decide +kernel
theorem subd7_3_14 : subd7_3 [1, -4] = true := by decide +kernel
theorem subd7_3_15 : subd7_3 [1, -3] = true := by decide +kernel
theorem subd7_3_16 : subd7_3 [1, -2] = true := by decide +kernel
theorem subd7_3_17 : subd7_3 [1, -1] = true := by decide +kernel
theorem subd7_3_18 : subd7_3 [1, 0] = true := by decide +kernel
theorem subd7_3_19 : subd7_3 [1, 1] = true := by decide +kernel
theorem subd7_3_20 : subd7_3 [1, 2] = true := by decide +kernel
theorem subd7_3_21 : subd7_3 [2] = true := by decide +kernel
theorem sbd7_3_0 : ∀ q ∈ blkd7_3_0, subd7_3 q = true := by
  unfold blkd7_3_0
  exact List.forall_mem_cons.2 ⟨subd7_3_0, List.forall_mem_cons.2 ⟨subd7_3_1, List.forall_mem_cons.2 ⟨subd7_3_2, List.forall_mem_cons.2 ⟨subd7_3_3, List.forall_mem_cons.2 ⟨subd7_3_4, List.forall_mem_cons.2 ⟨subd7_3_5, List.forall_mem_cons.2 ⟨subd7_3_6, List.forall_mem_cons.2 ⟨subd7_3_7, List.forall_mem_cons.2 ⟨subd7_3_8, List.forall_mem_cons.2 ⟨subd7_3_9, List.forall_mem_cons.2 ⟨subd7_3_10, List.forall_mem_cons.2 ⟨subd7_3_11, List.forall_mem_cons.2 ⟨subd7_3_12, List.forall_mem_cons.2 ⟨subd7_3_13, List.forall_mem_cons.2 ⟨subd7_3_14, List.forall_mem_cons.2 ⟨subd7_3_15, List.forall_mem_cons.2 ⟨subd7_3_16, List.forall_mem_cons.2 ⟨subd7_3_17, List.forall_mem_cons.2 ⟨subd7_3_18, List.forall_mem_cons.2 ⟨subd7_3_19, List.forall_mem_cons.2 ⟨subd7_3_20, List.forall_mem_cons.2 ⟨subd7_3_21, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd7_4 : ldCheck G d7_4.U d7_4.ms ldd7_4 = true := by decide +kernel
theorem pre_okd7_4 : subPre G cell7 d7_4 = true := by decide +kernel
theorem subd7_4_0 : subd7_4 [-2] = true := by decide +kernel
theorem subd7_4_1 : subd7_4 [-1, -3] = true := by decide +kernel
theorem subd7_4_2 : subd7_4 [-1, -2] = true := by decide +kernel
theorem subd7_4_3 : subd7_4 [-1, -1] = true := by decide +kernel
theorem subd7_4_4 : subd7_4 [-1, 0] = true := by decide +kernel
theorem subd7_4_5 : subd7_4 [-1, 1] = true := by decide +kernel
theorem subd7_4_6 : subd7_4 [-1, 2] = true := by decide +kernel
theorem subd7_4_7 : subd7_4 [-1, 3] = true := by decide +kernel
theorem subd7_4_8 : subd7_4 [0, -4] = true := by decide +kernel
theorem subd7_4_9 : subd7_4 [0, -3] = true := by decide +kernel
theorem subd7_4_10 : subd7_4 [0, -2] = true := by decide +kernel
theorem subd7_4_11 : subd7_4 [0, -1] = true := by decide +kernel
theorem subd7_4_12 : subd7_4 [0, 0] = true := by decide +kernel
theorem subd7_4_13 : subd7_4 [0, 1] = true := by decide +kernel
theorem subd7_4_14 : subd7_4 [0, 2] = true := by decide +kernel
theorem subd7_4_15 : subd7_4 [0, 3] = true := by decide +kernel
theorem subd7_4_16 : subd7_4 [1, -4] = true := by decide +kernel
theorem subd7_4_17 : subd7_4 [1, -3] = true := by decide +kernel
theorem subd7_4_18 : subd7_4 [1, -2] = true := by decide +kernel
theorem subd7_4_19 : subd7_4 [1, -1] = true := by decide +kernel
theorem subd7_4_20 : subd7_4 [1, 0] = true := by decide +kernel
theorem subd7_4_21 : subd7_4 [1, 1] = true := by decide +kernel
theorem subd7_4_22 : subd7_4 [1, 2] = true := by decide +kernel
theorem subd7_4_23 : subd7_4 [2] = true := by decide +kernel
theorem sbd7_4_0 : ∀ q ∈ blkd7_4_0, subd7_4 q = true := by
  unfold blkd7_4_0
  exact List.forall_mem_cons.2 ⟨subd7_4_0, List.forall_mem_cons.2 ⟨subd7_4_1, List.forall_mem_cons.2 ⟨subd7_4_2, List.forall_mem_cons.2 ⟨subd7_4_3, List.forall_mem_cons.2 ⟨subd7_4_4, List.forall_mem_cons.2 ⟨subd7_4_5, List.forall_mem_cons.2 ⟨subd7_4_6, List.forall_mem_cons.2 ⟨subd7_4_7, List.forall_mem_cons.2 ⟨subd7_4_8, List.forall_mem_cons.2 ⟨subd7_4_9, List.forall_mem_cons.2 ⟨subd7_4_10, List.forall_mem_cons.2 ⟨subd7_4_11, List.forall_mem_cons.2 ⟨subd7_4_12, List.forall_mem_cons.2 ⟨subd7_4_13, List.forall_mem_cons.2 ⟨subd7_4_14, List.forall_mem_cons.2 ⟨subd7_4_15, List.forall_mem_cons.2 ⟨subd7_4_16, List.forall_mem_cons.2 ⟨subd7_4_17, List.forall_mem_cons.2 ⟨subd7_4_18, List.forall_mem_cons.2 ⟨subd7_4_19, List.forall_mem_cons.2 ⟨subd7_4_20, List.forall_mem_cons.2 ⟨subd7_4_21, List.forall_mem_cons.2 ⟨subd7_4_22, List.forall_mem_cons.2 ⟨subd7_4_23, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd7_5 : ldCheck G d7_5.U d7_5.ms ldd7_5 = true := by decide +kernel
theorem pre_okd7_5 : subPre G cell7 d7_5 = true := by decide +kernel
theorem subd7_5_0 : subd7_5 [-2, -3] = true := by decide +kernel
theorem subd7_5_1 : subd7_5 [-2, -2] = true := by decide +kernel
theorem subd7_5_2 : subd7_5 [-2, -1] = true := by decide +kernel
theorem subd7_5_3 : subd7_5 [-2, 0] = true := by decide +kernel
theorem subd7_5_4 : subd7_5 [-2, 1] = true := by decide +kernel
theorem subd7_5_5 : subd7_5 [-2, 2] = true := by decide +kernel
theorem subd7_5_6 : subd7_5 [-2, 3] = true := by decide +kernel
theorem subd7_5_7 : subd7_5 [-1, -5] = true := by decide +kernel
theorem subd7_5_8 : subd7_5 [-1, -4] = true := by decide +kernel
theorem subd7_5_9 : subd7_5 [-1, -3] = true := by decide +kernel
theorem subd7_5_10 : subd7_5 [-1, -2] = true := by decide +kernel
theorem subd7_5_11 : subd7_5 [-1, -1] = true := by decide +kernel
theorem subd7_5_12 : subd7_5 [-1, 0] = true := by decide +kernel
theorem subd7_5_13 : subd7_5 [-1, 1] = true := by decide +kernel
theorem subd7_5_14 : subd7_5 [-1, 2] = true := by decide +kernel
theorem subd7_5_15 : subd7_5 [-1, 3] = true := by decide +kernel
theorem subd7_5_16 : subd7_5 [-1, 4] = true := by decide +kernel
theorem subd7_5_17 : subd7_5 [0, -5] = true := by decide +kernel
theorem subd7_5_18 : subd7_5 [0, -4] = true := by decide +kernel
theorem subd7_5_19 : subd7_5 [0, -3] = true := by decide +kernel
theorem subd7_5_20 : subd7_5 [0, -2] = true := by decide +kernel
theorem subd7_5_21 : subd7_5 [0, -1] = true := by decide +kernel
theorem subd7_5_22 : subd7_5 [0, 0] = true := by decide +kernel
theorem subd7_5_23 : subd7_5 [0, 1] = true := by decide +kernel
theorem subd7_5_24 : subd7_5 [0, 2] = true := by decide +kernel
theorem subd7_5_25 : subd7_5 [0, 3] = true := by decide +kernel
theorem subd7_5_26 : subd7_5 [0, 4] = true := by decide +kernel
theorem subd7_5_27 : subd7_5 [1, -5] = true := by decide +kernel
theorem subd7_5_28 : subd7_5 [1, -4] = true := by decide +kernel
theorem subd7_5_29 : subd7_5 [1, -3] = true := by decide +kernel
theorem subd7_5_30 : subd7_5 [1, -2] = true := by decide +kernel
theorem subd7_5_31 : subd7_5 [1, -1] = true := by decide +kernel
theorem sbd7_5_0 : ∀ q ∈ blkd7_5_0, subd7_5 q = true := by
  unfold blkd7_5_0
  exact List.forall_mem_cons.2 ⟨subd7_5_0, List.forall_mem_cons.2 ⟨subd7_5_1, List.forall_mem_cons.2 ⟨subd7_5_2, List.forall_mem_cons.2 ⟨subd7_5_3, List.forall_mem_cons.2 ⟨subd7_5_4, List.forall_mem_cons.2 ⟨subd7_5_5, List.forall_mem_cons.2 ⟨subd7_5_6, List.forall_mem_cons.2 ⟨subd7_5_7, List.forall_mem_cons.2 ⟨subd7_5_8, List.forall_mem_cons.2 ⟨subd7_5_9, List.forall_mem_cons.2 ⟨subd7_5_10, List.forall_mem_cons.2 ⟨subd7_5_11, List.forall_mem_cons.2 ⟨subd7_5_12, List.forall_mem_cons.2 ⟨subd7_5_13, List.forall_mem_cons.2 ⟨subd7_5_14, List.forall_mem_cons.2 ⟨subd7_5_15, List.forall_mem_cons.2 ⟨subd7_5_16, List.forall_mem_cons.2 ⟨subd7_5_17, List.forall_mem_cons.2 ⟨subd7_5_18, List.forall_mem_cons.2 ⟨subd7_5_19, List.forall_mem_cons.2 ⟨subd7_5_20, List.forall_mem_cons.2 ⟨subd7_5_21, List.forall_mem_cons.2 ⟨subd7_5_22, List.forall_mem_cons.2 ⟨subd7_5_23, List.forall_mem_cons.2 ⟨subd7_5_24, List.forall_mem_cons.2 ⟨subd7_5_25, List.forall_mem_cons.2 ⟨subd7_5_26, List.forall_mem_cons.2 ⟨subd7_5_27, List.forall_mem_cons.2 ⟨subd7_5_28, List.forall_mem_cons.2 ⟨subd7_5_29, List.forall_mem_cons.2 ⟨subd7_5_30, List.forall_mem_cons.2 ⟨subd7_5_31, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_5_32 : subd7_5 [1, 0] = true := by decide +kernel
theorem subd7_5_33 : subd7_5 [1, 1] = true := by decide +kernel
theorem subd7_5_34 : subd7_5 [1, 2] = true := by decide +kernel
theorem subd7_5_35 : subd7_5 [1, 3] = true := by decide +kernel
theorem subd7_5_36 : subd7_5 [1, 4] = true := by decide +kernel
theorem subd7_5_37 : subd7_5 [2, -4] = true := by decide +kernel
theorem subd7_5_38 : subd7_5 [2, -3] = true := by decide +kernel
theorem subd7_5_39 : subd7_5 [2, -2] = true := by decide +kernel
theorem subd7_5_40 : subd7_5 [2, -1] = true := by decide +kernel
theorem subd7_5_41 : subd7_5 [2, 0] = true := by decide +kernel
theorem subd7_5_42 : subd7_5 [2, 1] = true := by decide +kernel
theorem subd7_5_43 : subd7_5 [2, 2] = true := by decide +kernel
theorem sbd7_5_1 : ∀ q ∈ blkd7_5_1, subd7_5 q = true := by
  unfold blkd7_5_1
  exact List.forall_mem_cons.2 ⟨subd7_5_32, List.forall_mem_cons.2 ⟨subd7_5_33, List.forall_mem_cons.2 ⟨subd7_5_34, List.forall_mem_cons.2 ⟨subd7_5_35, List.forall_mem_cons.2 ⟨subd7_5_36, List.forall_mem_cons.2 ⟨subd7_5_37, List.forall_mem_cons.2 ⟨subd7_5_38, List.forall_mem_cons.2 ⟨subd7_5_39, List.forall_mem_cons.2 ⟨subd7_5_40, List.forall_mem_cons.2 ⟨subd7_5_41, List.forall_mem_cons.2 ⟨subd7_5_42, List.forall_mem_cons.2 ⟨subd7_5_43, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C083
