import ReflectZphi.Data.Cert3.C063.Base

namespace ReflectZphi.Data.Cert3.C063

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd5_1 : ldCheck G d5_1.U d5_1.ms ldd5_1 = true := by decide +kernel
theorem pre_okd5_1 : subPre G cell5 d5_1 = true := by decide +kernel
theorem subd5_1_0 : subd5_1 [] = true := by decide +kernel
theorem sbd5_1_0 : ∀ q ∈ blkd5_1_0, subd5_1 q = true := by
  unfold blkd5_1_0
  exact List.forall_mem_cons.2 ⟨subd5_1_0, List.forall_mem_nil _⟩
theorem ld_okd5_2 : ldCheck G d5_2.U d5_2.ms ldd5_2 = true := by decide +kernel
theorem pre_okd5_2 : subPre G cell5 d5_2 = true := by decide +kernel
theorem subd5_2_0 : subd5_2 [-3] = true := by decide +kernel
theorem subd5_2_1 : subd5_2 [-2] = true := by decide +kernel
theorem subd5_2_2 : subd5_2 [-1, -4] = true := by decide +kernel
theorem subd5_2_3 : subd5_2 [-1, -3] = true := by decide +kernel
theorem subd5_2_4 : subd5_2 [-1, -2] = true := by decide +kernel
theorem subd5_2_5 : subd5_2 [-1, -1] = true := by decide +kernel
theorem subd5_2_6 : subd5_2 [-1, 0] = true := by decide +kernel
theorem subd5_2_7 : subd5_2 [-1, 1] = true := by decide +kernel
theorem subd5_2_8 : subd5_2 [-1, 2] = true := by decide +kernel
theorem subd5_2_9 : subd5_2 [-1, 3] = true := by decide +kernel
theorem subd5_2_10 : subd5_2 [0, -4] = true := by decide +kernel
theorem subd5_2_11 : subd5_2 [0, -3] = true := by decide +kernel
theorem subd5_2_12 : subd5_2 [0, -2] = true := by decide +kernel
theorem subd5_2_13 : subd5_2 [0, -1] = true := by decide +kernel
theorem subd5_2_14 : subd5_2 [0, 0] = true := by decide +kernel
theorem subd5_2_15 : subd5_2 [0, 1] = true := by decide +kernel
theorem subd5_2_16 : subd5_2 [0, 2] = true := by decide +kernel
theorem subd5_2_17 : subd5_2 [0, 3] = true := by decide +kernel
theorem subd5_2_18 : subd5_2 [1, -4] = true := by decide +kernel
theorem subd5_2_19 : subd5_2 [1, -3] = true := by decide +kernel
theorem subd5_2_20 : subd5_2 [1, -2] = true := by decide +kernel
theorem subd5_2_21 : subd5_2 [1, -1] = true := by decide +kernel
theorem subd5_2_22 : subd5_2 [1, 0] = true := by decide +kernel
theorem subd5_2_23 : subd5_2 [1, 1] = true := by decide +kernel
theorem subd5_2_24 : subd5_2 [1, 2] = true := by decide +kernel
theorem subd5_2_25 : subd5_2 [1, 3] = true := by decide +kernel
theorem subd5_2_26 : subd5_2 [2] = true := by decide +kernel
theorem subd5_2_27 : subd5_2 [3] = true := by decide +kernel
theorem sbd5_2_0 : ∀ q ∈ blkd5_2_0, subd5_2 q = true := by
  unfold blkd5_2_0
  exact List.forall_mem_cons.2 ⟨subd5_2_0, List.forall_mem_cons.2 ⟨subd5_2_1, List.forall_mem_cons.2 ⟨subd5_2_2, List.forall_mem_cons.2 ⟨subd5_2_3, List.forall_mem_cons.2 ⟨subd5_2_4, List.forall_mem_cons.2 ⟨subd5_2_5, List.forall_mem_cons.2 ⟨subd5_2_6, List.forall_mem_cons.2 ⟨subd5_2_7, List.forall_mem_cons.2 ⟨subd5_2_8, List.forall_mem_cons.2 ⟨subd5_2_9, List.forall_mem_cons.2 ⟨subd5_2_10, List.forall_mem_cons.2 ⟨subd5_2_11, List.forall_mem_cons.2 ⟨subd5_2_12, List.forall_mem_cons.2 ⟨subd5_2_13, List.forall_mem_cons.2 ⟨subd5_2_14, List.forall_mem_cons.2 ⟨subd5_2_15, List.forall_mem_cons.2 ⟨subd5_2_16, List.forall_mem_cons.2 ⟨subd5_2_17, List.forall_mem_cons.2 ⟨subd5_2_18, List.forall_mem_cons.2 ⟨subd5_2_19, List.forall_mem_cons.2 ⟨subd5_2_20, List.forall_mem_cons.2 ⟨subd5_2_21, List.forall_mem_cons.2 ⟨subd5_2_22, List.forall_mem_cons.2 ⟨subd5_2_23, List.forall_mem_cons.2 ⟨subd5_2_24, List.forall_mem_cons.2 ⟨subd5_2_25, List.forall_mem_cons.2 ⟨subd5_2_26, List.forall_mem_cons.2 ⟨subd5_2_27, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd6_0 : ldCheck G d6_0.U d6_0.ms ldd6_0 = true := by decide +kernel
theorem pre_okd6_0 : subPre G cell6 d6_0 = true := by decide +kernel
theorem subd6_0_0 : subd6_0 [] = true := by decide +kernel
theorem sbd6_0_0 : ∀ q ∈ blkd6_0_0, subd6_0 q = true := by
  unfold blkd6_0_0
  exact List.forall_mem_cons.2 ⟨subd6_0_0, List.forall_mem_nil _⟩
theorem ld_okd6_1 : ldCheck G d6_1.U d6_1.ms ldd6_1 = true := by decide +kernel
theorem pre_okd6_1 : subPre G cell6 d6_1 = true := by decide +kernel
theorem subd6_1_0 : subd6_1 [] = true := by decide +kernel
theorem sbd6_1_0 : ∀ q ∈ blkd6_1_0, subd6_1 q = true := by
  unfold blkd6_1_0
  exact List.forall_mem_cons.2 ⟨subd6_1_0, List.forall_mem_nil _⟩
theorem ld_okd6_2 : ldCheck G d6_2.U d6_2.ms ldd6_2 = true := by decide +kernel
theorem pre_okd6_2 : subPre G cell6 d6_2 = true := by decide +kernel
theorem subd6_2_0 : subd6_2 [-1] = true := by decide +kernel
theorem subd6_2_1 : subd6_2 [0] = true := by decide +kernel
theorem subd6_2_2 : subd6_2 [1] = true := by decide +kernel
theorem sbd6_2_0 : ∀ q ∈ blkd6_2_0, subd6_2 q = true := by
  unfold blkd6_2_0
  exact List.forall_mem_cons.2 ⟨subd6_2_0, List.forall_mem_cons.2 ⟨subd6_2_1, List.forall_mem_cons.2 ⟨subd6_2_2, List.forall_mem_nil _⟩⟩⟩

end ReflectZphi.Data.Cert3.C063
