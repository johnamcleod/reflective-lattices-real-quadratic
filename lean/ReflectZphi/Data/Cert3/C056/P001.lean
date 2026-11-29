import ReflectZphi.Data.Cert3.C056.Base

namespace ReflectZphi.Data.Cert3.C056

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd4_0 : ldCheck G d4_0.U d4_0.ms ldd4_0 = true := by decide +kernel
theorem pre_okd4_0 : subPre G cell4 d4_0 = true := by decide +kernel
theorem subd4_0_0 : subd4_0 [-3] = true := by decide +kernel
theorem subd4_0_1 : subd4_0 [-2] = true := by decide +kernel
theorem subd4_0_2 : subd4_0 [-1] = true := by decide +kernel
theorem subd4_0_3 : subd4_0 [0] = true := by decide +kernel
theorem subd4_0_4 : subd4_0 [1] = true := by decide +kernel
theorem subd4_0_5 : subd4_0 [2] = true := by decide +kernel
theorem subd4_0_6 : subd4_0 [3] = true := by decide +kernel
theorem sbd4_0_0 : ∀ q ∈ blkd4_0_0, subd4_0 q = true := by
  unfold blkd4_0_0
  exact List.forall_mem_cons.2 ⟨subd4_0_0, List.forall_mem_cons.2 ⟨subd4_0_1, List.forall_mem_cons.2 ⟨subd4_0_2, List.forall_mem_cons.2 ⟨subd4_0_3, List.forall_mem_cons.2 ⟨subd4_0_4, List.forall_mem_cons.2 ⟨subd4_0_5, List.forall_mem_cons.2 ⟨subd4_0_6, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd4_1 : ldCheck G d4_1.U d4_1.ms ldd4_1 = true := by decide +kernel
theorem pre_okd4_1 : subPre G cell4 d4_1 = true := by decide +kernel
theorem subd4_1_0 : subd4_1 [] = true := by decide +kernel
theorem sbd4_1_0 : ∀ q ∈ blkd4_1_0, subd4_1 q = true := by
  unfold blkd4_1_0
  exact List.forall_mem_cons.2 ⟨subd4_1_0, List.forall_mem_nil _⟩
theorem ld_okd5_0 : ldCheck G d5_0.U d5_0.ms ldd5_0 = true := by decide +kernel
theorem pre_okd5_0 : subPre G cell5 d5_0 = true := by decide +kernel
theorem subd5_0_0 : subd5_0 [-3] = true := by decide +kernel
theorem subd5_0_1 : subd5_0 [-2] = true := by decide +kernel
theorem subd5_0_2 : subd5_0 [-1, -4] = true := by decide +kernel
theorem subd5_0_3 : subd5_0 [-1, -3] = true := by decide +kernel
theorem subd5_0_4 : subd5_0 [-1, -2] = true := by decide +kernel
theorem subd5_0_5 : subd5_0 [-1, -1] = true := by decide +kernel
theorem subd5_0_6 : subd5_0 [-1, 0] = true := by decide +kernel
theorem subd5_0_7 : subd5_0 [-1, 1] = true := by decide +kernel
theorem subd5_0_8 : subd5_0 [-1, 2] = true := by decide +kernel
theorem subd5_0_9 : subd5_0 [0, -3] = true := by decide +kernel
theorem subd5_0_10 : subd5_0 [0, -2] = true := by decide +kernel
theorem subd5_0_11 : subd5_0 [0, -1] = true := by decide +kernel
theorem subd5_0_12 : subd5_0 [0, 0] = true := by decide +kernel
theorem subd5_0_13 : subd5_0 [0, 1] = true := by decide +kernel
theorem subd5_0_14 : subd5_0 [0, 2] = true := by decide +kernel
theorem subd5_0_15 : subd5_0 [1, -3] = true := by decide +kernel
theorem subd5_0_16 : subd5_0 [1, -2] = true := by decide +kernel
theorem subd5_0_17 : subd5_0 [1, -1] = true := by decide +kernel
theorem subd5_0_18 : subd5_0 [1, 0] = true := by decide +kernel
theorem subd5_0_19 : subd5_0 [1, 1] = true := by decide +kernel
theorem subd5_0_20 : subd5_0 [1, 2] = true := by decide +kernel
theorem subd5_0_21 : subd5_0 [1, 3] = true := by decide +kernel
theorem subd5_0_22 : subd5_0 [2] = true := by decide +kernel
theorem subd5_0_23 : subd5_0 [3] = true := by decide +kernel
theorem sbd5_0_0 : ∀ q ∈ blkd5_0_0, subd5_0 q = true := by
  unfold blkd5_0_0
  exact List.forall_mem_cons.2 ⟨subd5_0_0, List.forall_mem_cons.2 ⟨subd5_0_1, List.forall_mem_cons.2 ⟨subd5_0_2, List.forall_mem_cons.2 ⟨subd5_0_3, List.forall_mem_cons.2 ⟨subd5_0_4, List.forall_mem_cons.2 ⟨subd5_0_5, List.forall_mem_cons.2 ⟨subd5_0_6, List.forall_mem_cons.2 ⟨subd5_0_7, List.forall_mem_cons.2 ⟨subd5_0_8, List.forall_mem_cons.2 ⟨subd5_0_9, List.forall_mem_cons.2 ⟨subd5_0_10, List.forall_mem_cons.2 ⟨subd5_0_11, List.forall_mem_cons.2 ⟨subd5_0_12, List.forall_mem_cons.2 ⟨subd5_0_13, List.forall_mem_cons.2 ⟨subd5_0_14, List.forall_mem_cons.2 ⟨subd5_0_15, List.forall_mem_cons.2 ⟨subd5_0_16, List.forall_mem_cons.2 ⟨subd5_0_17, List.forall_mem_cons.2 ⟨subd5_0_18, List.forall_mem_cons.2 ⟨subd5_0_19, List.forall_mem_cons.2 ⟨subd5_0_20, List.forall_mem_cons.2 ⟨subd5_0_21, List.forall_mem_cons.2 ⟨subd5_0_22, List.forall_mem_cons.2 ⟨subd5_0_23, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd5_1 : ldCheck G d5_1.U d5_1.ms ldd5_1 = true := by decide +kernel
theorem pre_okd5_1 : subPre G cell5 d5_1 = true := by decide +kernel
theorem subd5_1_0 : subd5_1 [] = true := by decide +kernel
theorem sbd5_1_0 : ∀ q ∈ blkd5_1_0, subd5_1 q = true := by
  unfold blkd5_1_0
  exact List.forall_mem_cons.2 ⟨subd5_1_0, List.forall_mem_nil _⟩
theorem ld_okd6_0 : ldCheck G d6_0.U d6_0.ms ldd6_0 = true := by decide +kernel
theorem pre_okd6_0 : subPre G cell6 d6_0 = true := by decide +kernel
theorem subd6_0_0 : subd6_0 [-2] = true := by decide +kernel
theorem subd6_0_1 : subd6_0 [-1] = true := by decide +kernel
theorem subd6_0_2 : subd6_0 [0] = true := by decide +kernel
theorem subd6_0_3 : subd6_0 [1] = true := by decide +kernel
theorem subd6_0_4 : subd6_0 [2] = true := by decide +kernel
theorem sbd6_0_0 : ∀ q ∈ blkd6_0_0, subd6_0 q = true := by
  unfold blkd6_0_0
  exact List.forall_mem_cons.2 ⟨subd6_0_0, List.forall_mem_cons.2 ⟨subd6_0_1, List.forall_mem_cons.2 ⟨subd6_0_2, List.forall_mem_cons.2 ⟨subd6_0_3, List.forall_mem_cons.2 ⟨subd6_0_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd6_1 : ldCheck G d6_1.U d6_1.ms ldd6_1 = true := by decide +kernel
theorem pre_okd6_1 : subPre G cell6 d6_1 = true := by decide +kernel
theorem subd6_1_0 : subd6_1 [] = true := by decide +kernel
theorem sbd6_1_0 : ∀ q ∈ blkd6_1_0, subd6_1 q = true := by
  unfold blkd6_1_0
  exact List.forall_mem_cons.2 ⟨subd6_1_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C056
