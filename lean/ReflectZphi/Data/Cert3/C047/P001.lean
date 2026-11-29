import ReflectZphi.Data.Cert3.C047.Base

namespace ReflectZphi.Data.Cert3.C047

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd3_1 : ldCheck G d3_1.U d3_1.ms ldd3_1 = true := by decide +kernel
theorem pre_okd3_1 : subPre G cell3 d3_1 = true := by decide +kernel
theorem subd3_1_0 : subd3_1 [-2] = true := by decide +kernel
theorem subd3_1_1 : subd3_1 [-1, -4] = true := by decide +kernel
theorem subd3_1_2 : subd3_1 [-1, -3] = true := by decide +kernel
theorem subd3_1_3 : subd3_1 [-1, -2] = true := by decide +kernel
theorem subd3_1_4 : subd3_1 [-1, -1] = true := by decide +kernel
theorem subd3_1_5 : subd3_1 [-1, 0] = true := by decide +kernel
theorem subd3_1_6 : subd3_1 [-1, 1] = true := by decide +kernel
theorem subd3_1_7 : subd3_1 [-1, 2] = true := by decide +kernel
theorem subd3_1_8 : subd3_1 [0, -4] = true := by decide +kernel
theorem subd3_1_9 : subd3_1 [0, -3] = true := by decide +kernel
theorem subd3_1_10 : subd3_1 [0, -2] = true := by decide +kernel
theorem subd3_1_11 : subd3_1 [0, -1] = true := by decide +kernel
theorem subd3_1_12 : subd3_1 [0, 0] = true := by decide +kernel
theorem subd3_1_13 : subd3_1 [0, 1] = true := by decide +kernel
theorem subd3_1_14 : subd3_1 [0, 2] = true := by decide +kernel
theorem subd3_1_15 : subd3_1 [0, 3] = true := by decide +kernel
theorem subd3_1_16 : subd3_1 [1, -3] = true := by decide +kernel
theorem subd3_1_17 : subd3_1 [1, -2] = true := by decide +kernel
theorem subd3_1_18 : subd3_1 [1, -1] = true := by decide +kernel
theorem subd3_1_19 : subd3_1 [1, 0] = true := by decide +kernel
theorem subd3_1_20 : subd3_1 [1, 1] = true := by decide +kernel
theorem subd3_1_21 : subd3_1 [1, 2] = true := by decide +kernel
theorem subd3_1_22 : subd3_1 [1, 3] = true := by decide +kernel
theorem subd3_1_23 : subd3_1 [2] = true := by decide +kernel
theorem sbd3_1_0 : ∀ q ∈ blkd3_1_0, subd3_1 q = true := by
  unfold blkd3_1_0
  exact List.forall_mem_cons.2 ⟨subd3_1_0, List.forall_mem_cons.2 ⟨subd3_1_1, List.forall_mem_cons.2 ⟨subd3_1_2, List.forall_mem_cons.2 ⟨subd3_1_3, List.forall_mem_cons.2 ⟨subd3_1_4, List.forall_mem_cons.2 ⟨subd3_1_5, List.forall_mem_cons.2 ⟨subd3_1_6, List.forall_mem_cons.2 ⟨subd3_1_7, List.forall_mem_cons.2 ⟨subd3_1_8, List.forall_mem_cons.2 ⟨subd3_1_9, List.forall_mem_cons.2 ⟨subd3_1_10, List.forall_mem_cons.2 ⟨subd3_1_11, List.forall_mem_cons.2 ⟨subd3_1_12, List.forall_mem_cons.2 ⟨subd3_1_13, List.forall_mem_cons.2 ⟨subd3_1_14, List.forall_mem_cons.2 ⟨subd3_1_15, List.forall_mem_cons.2 ⟨subd3_1_16, List.forall_mem_cons.2 ⟨subd3_1_17, List.forall_mem_cons.2 ⟨subd3_1_18, List.forall_mem_cons.2 ⟨subd3_1_19, List.forall_mem_cons.2 ⟨subd3_1_20, List.forall_mem_cons.2 ⟨subd3_1_21, List.forall_mem_cons.2 ⟨subd3_1_22, List.forall_mem_cons.2 ⟨subd3_1_23, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd4_0 : ldCheck G d4_0.U d4_0.ms ldd4_0 = true := by decide +kernel
theorem pre_okd4_0 : subPre G cell4 d4_0 = true := by decide +kernel
theorem subd4_0_0 : subd4_0 [] = true := by decide +kernel
theorem sbd4_0_0 : ∀ q ∈ blkd4_0_0, subd4_0 q = true := by
  unfold blkd4_0_0
  exact List.forall_mem_cons.2 ⟨subd4_0_0, List.forall_mem_nil _⟩
theorem ld_okd4_1 : ldCheck G d4_1.U d4_1.ms ldd4_1 = true := by decide +kernel
theorem pre_okd4_1 : subPre G cell4 d4_1 = true := by decide +kernel
theorem subd4_1_0 : subd4_1 [-2] = true := by decide +kernel
theorem subd4_1_1 : subd4_1 [-1, -4] = true := by decide +kernel
theorem subd4_1_2 : subd4_1 [-1, -3] = true := by decide +kernel
theorem subd4_1_3 : subd4_1 [-1, -2] = true := by decide +kernel
theorem subd4_1_4 : subd4_1 [-1, -1] = true := by decide +kernel
theorem subd4_1_5 : subd4_1 [-1, 0] = true := by decide +kernel
theorem subd4_1_6 : subd4_1 [-1, 1] = true := by decide +kernel
theorem subd4_1_7 : subd4_1 [-1, 2] = true := by decide +kernel
theorem subd4_1_8 : subd4_1 [-1, 3] = true := by decide +kernel
theorem subd4_1_9 : subd4_1 [0, -4] = true := by decide +kernel
theorem subd4_1_10 : subd4_1 [0, -3] = true := by decide +kernel
theorem subd4_1_11 : subd4_1 [0, -2] = true := by decide +kernel
theorem subd4_1_12 : subd4_1 [0, -1] = true := by decide +kernel
theorem subd4_1_13 : subd4_1 [0, 0] = true := by decide +kernel
theorem subd4_1_14 : subd4_1 [0, 1] = true := by decide +kernel
theorem subd4_1_15 : subd4_1 [0, 2] = true := by decide +kernel
theorem subd4_1_16 : subd4_1 [0, 3] = true := by decide +kernel
theorem subd4_1_17 : subd4_1 [1, -4] = true := by decide +kernel
theorem subd4_1_18 : subd4_1 [1, -3] = true := by decide +kernel
theorem subd4_1_19 : subd4_1 [1, -2] = true := by decide +kernel
theorem subd4_1_20 : subd4_1 [1, -1] = true := by decide +kernel
theorem subd4_1_21 : subd4_1 [1, 0] = true := by decide +kernel
theorem subd4_1_22 : subd4_1 [1, 1] = true := by decide +kernel
theorem subd4_1_23 : subd4_1 [1, 2] = true := by decide +kernel
theorem subd4_1_24 : subd4_1 [1, 3] = true := by decide +kernel
theorem subd4_1_25 : subd4_1 [2] = true := by decide +kernel
theorem sbd4_1_0 : ∀ q ∈ blkd4_1_0, subd4_1 q = true := by
  unfold blkd4_1_0
  exact List.forall_mem_cons.2 ⟨subd4_1_0, List.forall_mem_cons.2 ⟨subd4_1_1, List.forall_mem_cons.2 ⟨subd4_1_2, List.forall_mem_cons.2 ⟨subd4_1_3, List.forall_mem_cons.2 ⟨subd4_1_4, List.forall_mem_cons.2 ⟨subd4_1_5, List.forall_mem_cons.2 ⟨subd4_1_6, List.forall_mem_cons.2 ⟨subd4_1_7, List.forall_mem_cons.2 ⟨subd4_1_8, List.forall_mem_cons.2 ⟨subd4_1_9, List.forall_mem_cons.2 ⟨subd4_1_10, List.forall_mem_cons.2 ⟨subd4_1_11, List.forall_mem_cons.2 ⟨subd4_1_12, List.forall_mem_cons.2 ⟨subd4_1_13, List.forall_mem_cons.2 ⟨subd4_1_14, List.forall_mem_cons.2 ⟨subd4_1_15, List.forall_mem_cons.2 ⟨subd4_1_16, List.forall_mem_cons.2 ⟨subd4_1_17, List.forall_mem_cons.2 ⟨subd4_1_18, List.forall_mem_cons.2 ⟨subd4_1_19, List.forall_mem_cons.2 ⟨subd4_1_20, List.forall_mem_cons.2 ⟨subd4_1_21, List.forall_mem_cons.2 ⟨subd4_1_22, List.forall_mem_cons.2 ⟨subd4_1_23, List.forall_mem_cons.2 ⟨subd4_1_24, List.forall_mem_cons.2 ⟨subd4_1_25, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd5_0 : ldCheck G d5_0.U d5_0.ms ldd5_0 = true := by decide +kernel
theorem pre_okd5_0 : subPre G cell5 d5_0 = true := by decide +kernel
theorem subd5_0_0 : subd5_0 [] = true := by decide +kernel
theorem sbd5_0_0 : ∀ q ∈ blkd5_0_0, subd5_0 q = true := by
  unfold blkd5_0_0
  exact List.forall_mem_cons.2 ⟨subd5_0_0, List.forall_mem_nil _⟩
theorem ld_okd5_1 : ldCheck G d5_1.U d5_1.ms ldd5_1 = true := by decide +kernel
theorem pre_okd5_1 : subPre G cell5 d5_1 = true := by decide +kernel
theorem subd5_1_0 : subd5_1 [-1] = true := by decide +kernel
theorem subd5_1_1 : subd5_1 [0] = true := by decide +kernel
theorem subd5_1_2 : subd5_1 [1] = true := by decide +kernel
theorem sbd5_1_0 : ∀ q ∈ blkd5_1_0, subd5_1 q = true := by
  unfold blkd5_1_0
  exact List.forall_mem_cons.2 ⟨subd5_1_0, List.forall_mem_cons.2 ⟨subd5_1_1, List.forall_mem_cons.2 ⟨subd5_1_2, List.forall_mem_nil _⟩⟩⟩

end ReflectZphi.Data.Cert3.C047
