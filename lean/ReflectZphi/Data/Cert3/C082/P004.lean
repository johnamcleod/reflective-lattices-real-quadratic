import ReflectZphi.Data.Cert3.C082.Base

namespace ReflectZphi.Data.Cert3.C082

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd6_4 : ldCheck G d6_4.U d6_4.ms ldd6_4 = true := by decide +kernel
theorem pre_okd6_4 : subPre G cell6 d6_4 = true := by decide +kernel
theorem subd6_4_0 : subd6_4 [-3] = true := by decide +kernel
theorem subd6_4_1 : subd6_4 [-2] = true := by decide +kernel
theorem subd6_4_2 : subd6_4 [-1, -4] = true := by decide +kernel
theorem subd6_4_3 : subd6_4 [-1, -3] = true := by decide +kernel
theorem subd6_4_4 : subd6_4 [-1, -2] = true := by decide +kernel
theorem subd6_4_5 : subd6_4 [-1, -1] = true := by decide +kernel
theorem subd6_4_6 : subd6_4 [-1, 0] = true := by decide +kernel
theorem subd6_4_7 : subd6_4 [-1, 1] = true := by decide +kernel
theorem subd6_4_8 : subd6_4 [-1, 2] = true := by decide +kernel
theorem subd6_4_9 : subd6_4 [-1, 3] = true := by decide +kernel
theorem subd6_4_10 : subd6_4 [0, -4] = true := by decide +kernel
theorem subd6_4_11 : subd6_4 [0, -3] = true := by decide +kernel
theorem subd6_4_12 : subd6_4 [0, -2] = true := by decide +kernel
theorem subd6_4_13 : subd6_4 [0, -1] = true := by decide +kernel
theorem subd6_4_14 : subd6_4 [0, 0] = true := by decide +kernel
theorem subd6_4_15 : subd6_4 [0, 1] = true := by decide +kernel
theorem subd6_4_16 : subd6_4 [0, 2] = true := by decide +kernel
theorem subd6_4_17 : subd6_4 [0, 3] = true := by decide +kernel
theorem subd6_4_18 : subd6_4 [1, -4] = true := by decide +kernel
theorem subd6_4_19 : subd6_4 [1, -3] = true := by decide +kernel
theorem subd6_4_20 : subd6_4 [1, -2] = true := by decide +kernel
theorem subd6_4_21 : subd6_4 [1, -1] = true := by decide +kernel
theorem subd6_4_22 : subd6_4 [1, 0] = true := by decide +kernel
theorem subd6_4_23 : subd6_4 [1, 1] = true := by decide +kernel
theorem subd6_4_24 : subd6_4 [1, 2] = true := by decide +kernel
theorem subd6_4_25 : subd6_4 [1, 3] = true := by decide +kernel
theorem subd6_4_26 : subd6_4 [2] = true := by decide +kernel
theorem subd6_4_27 : subd6_4 [3] = true := by decide +kernel
theorem sbd6_4_0 : ∀ q ∈ blkd6_4_0, subd6_4 q = true := by
  unfold blkd6_4_0
  exact List.forall_mem_cons.2 ⟨subd6_4_0, List.forall_mem_cons.2 ⟨subd6_4_1, List.forall_mem_cons.2 ⟨subd6_4_2, List.forall_mem_cons.2 ⟨subd6_4_3, List.forall_mem_cons.2 ⟨subd6_4_4, List.forall_mem_cons.2 ⟨subd6_4_5, List.forall_mem_cons.2 ⟨subd6_4_6, List.forall_mem_cons.2 ⟨subd6_4_7, List.forall_mem_cons.2 ⟨subd6_4_8, List.forall_mem_cons.2 ⟨subd6_4_9, List.forall_mem_cons.2 ⟨subd6_4_10, List.forall_mem_cons.2 ⟨subd6_4_11, List.forall_mem_cons.2 ⟨subd6_4_12, List.forall_mem_cons.2 ⟨subd6_4_13, List.forall_mem_cons.2 ⟨subd6_4_14, List.forall_mem_cons.2 ⟨subd6_4_15, List.forall_mem_cons.2 ⟨subd6_4_16, List.forall_mem_cons.2 ⟨subd6_4_17, List.forall_mem_cons.2 ⟨subd6_4_18, List.forall_mem_cons.2 ⟨subd6_4_19, List.forall_mem_cons.2 ⟨subd6_4_20, List.forall_mem_cons.2 ⟨subd6_4_21, List.forall_mem_cons.2 ⟨subd6_4_22, List.forall_mem_cons.2 ⟨subd6_4_23, List.forall_mem_cons.2 ⟨subd6_4_24, List.forall_mem_cons.2 ⟨subd6_4_25, List.forall_mem_cons.2 ⟨subd6_4_26, List.forall_mem_cons.2 ⟨subd6_4_27, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd7_0 : ldCheck G d7_0.U d7_0.ms ldd7_0 = true := by decide +kernel
theorem pre_okd7_0 : subPre G cell7 d7_0 = true := by decide +kernel
theorem subd7_0_0 : subd7_0 [] = true := by decide +kernel
theorem sbd7_0_0 : ∀ q ∈ blkd7_0_0, subd7_0 q = true := by
  unfold blkd7_0_0
  exact List.forall_mem_cons.2 ⟨subd7_0_0, List.forall_mem_nil _⟩
theorem ld_okd7_1 : ldCheck G d7_1.U d7_1.ms ldd7_1 = true := by decide +kernel
theorem pre_okd7_1 : subPre G cell7 d7_1 = true := by decide +kernel
theorem subd7_1_0 : subd7_1 [] = true := by decide +kernel
theorem sbd7_1_0 : ∀ q ∈ blkd7_1_0, subd7_1 q = true := by
  unfold blkd7_1_0
  exact List.forall_mem_cons.2 ⟨subd7_1_0, List.forall_mem_nil _⟩
theorem ld_okd7_2 : ldCheck G d7_2.U d7_2.ms ldd7_2 = true := by decide +kernel
theorem pre_okd7_2 : subPre G cell7 d7_2 = true := by decide +kernel
theorem subd7_2_0 : subd7_2 [] = true := by decide +kernel
theorem sbd7_2_0 : ∀ q ∈ blkd7_2_0, subd7_2 q = true := by
  unfold blkd7_2_0
  exact List.forall_mem_cons.2 ⟨subd7_2_0, List.forall_mem_nil _⟩
theorem ld_okd7_3 : ldCheck G d7_3.U d7_3.ms ldd7_3 = true := by decide +kernel
theorem pre_okd7_3 : subPre G cell7 d7_3 = true := by decide +kernel
theorem subd7_3_0 : subd7_3 [] = true := by decide +kernel
theorem sbd7_3_0 : ∀ q ∈ blkd7_3_0, subd7_3 q = true := by
  unfold blkd7_3_0
  exact List.forall_mem_cons.2 ⟨subd7_3_0, List.forall_mem_nil _⟩
theorem ld_okd7_4 : ldCheck G d7_4.U d7_4.ms ldd7_4 = true := by decide +kernel
theorem pre_okd7_4 : subPre G cell7 d7_4 = true := by decide +kernel
theorem subd7_4_0 : subd7_4 [-2] = true := by decide +kernel
theorem subd7_4_1 : subd7_4 [-1, -2] = true := by decide +kernel
theorem subd7_4_2 : subd7_4 [-1, -1] = true := by decide +kernel
theorem subd7_4_3 : subd7_4 [-1, 0] = true := by decide +kernel
theorem subd7_4_4 : subd7_4 [-1, 1] = true := by decide +kernel
theorem subd7_4_5 : subd7_4 [-1, 2] = true := by decide +kernel
theorem subd7_4_6 : subd7_4 [0, -3] = true := by decide +kernel
theorem subd7_4_7 : subd7_4 [0, -2] = true := by decide +kernel
theorem subd7_4_8 : subd7_4 [0, -1] = true := by decide +kernel
theorem subd7_4_9 : subd7_4 [0, 0] = true := by decide +kernel
theorem subd7_4_10 : subd7_4 [0, 1] = true := by decide +kernel
theorem subd7_4_11 : subd7_4 [0, 2] = true := by decide +kernel
theorem subd7_4_12 : subd7_4 [1, -3] = true := by decide +kernel
theorem subd7_4_13 : subd7_4 [1, -2] = true := by decide +kernel
theorem subd7_4_14 : subd7_4 [1, -1] = true := by decide +kernel
theorem subd7_4_15 : subd7_4 [1, 0] = true := by decide +kernel
theorem subd7_4_16 : subd7_4 [1, 1] = true := by decide +kernel
theorem subd7_4_17 : subd7_4 [2] = true := by decide +kernel
theorem sbd7_4_0 : ∀ q ∈ blkd7_4_0, subd7_4 q = true := by
  unfold blkd7_4_0
  exact List.forall_mem_cons.2 ⟨subd7_4_0, List.forall_mem_cons.2 ⟨subd7_4_1, List.forall_mem_cons.2 ⟨subd7_4_2, List.forall_mem_cons.2 ⟨subd7_4_3, List.forall_mem_cons.2 ⟨subd7_4_4, List.forall_mem_cons.2 ⟨subd7_4_5, List.forall_mem_cons.2 ⟨subd7_4_6, List.forall_mem_cons.2 ⟨subd7_4_7, List.forall_mem_cons.2 ⟨subd7_4_8, List.forall_mem_cons.2 ⟨subd7_4_9, List.forall_mem_cons.2 ⟨subd7_4_10, List.forall_mem_cons.2 ⟨subd7_4_11, List.forall_mem_cons.2 ⟨subd7_4_12, List.forall_mem_cons.2 ⟨subd7_4_13, List.forall_mem_cons.2 ⟨subd7_4_14, List.forall_mem_cons.2 ⟨subd7_4_15, List.forall_mem_cons.2 ⟨subd7_4_16, List.forall_mem_cons.2 ⟨subd7_4_17, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd8_0 : ldCheck G d8_0.U d8_0.ms ldd8_0 = true := by decide +kernel
theorem pre_okd8_0 : subPre G cell8 d8_0 = true := by decide +kernel
theorem subd8_0_0 : subd8_0 [] = true := by decide +kernel
theorem sbd8_0_0 : ∀ q ∈ blkd8_0_0, subd8_0 q = true := by
  unfold blkd8_0_0
  exact List.forall_mem_cons.2 ⟨subd8_0_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C082
