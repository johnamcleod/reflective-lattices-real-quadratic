import ReflectZphi.Data.Cert3.C049.Base

namespace ReflectZphi.Data.Cert3.C049

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem subd5_0_0 : subd5_0 [-2] = true := by decide +kernel
theorem subd5_0_1 : subd5_0 [-1, -3] = true := by decide +kernel
theorem subd5_0_2 : subd5_0 [-1, -2] = true := by decide +kernel
theorem subd5_0_3 : subd5_0 [-1, -1] = true := by decide +kernel
theorem subd5_0_4 : subd5_0 [-1, 0] = true := by decide +kernel
theorem subd5_0_5 : subd5_0 [-1, 1] = true := by decide +kernel
theorem subd5_0_6 : subd5_0 [-1, 2] = true := by decide +kernel
theorem subd5_0_7 : subd5_0 [0, -3] = true := by decide +kernel
theorem subd5_0_8 : subd5_0 [0, -2] = true := by decide +kernel
theorem subd5_0_9 : subd5_0 [0, -1] = true := by decide +kernel
theorem subd5_0_10 : subd5_0 [0, 0] = true := by decide +kernel
theorem subd5_0_11 : subd5_0 [0, 1] = true := by decide +kernel
theorem subd5_0_12 : subd5_0 [0, 2] = true := by decide +kernel
theorem subd5_0_13 : subd5_0 [1, -3] = true := by decide +kernel
theorem subd5_0_14 : subd5_0 [1, -2] = true := by decide +kernel
theorem subd5_0_15 : subd5_0 [1, -1] = true := by decide +kernel
theorem subd5_0_16 : subd5_0 [1, 0] = true := by decide +kernel
theorem subd5_0_17 : subd5_0 [1, 1] = true := by decide +kernel
theorem subd5_0_18 : subd5_0 [1, 2] = true := by decide +kernel
theorem subd5_0_19 : subd5_0 [2] = true := by decide +kernel
theorem sbd5_0_0 : ∀ q ∈ blkd5_0_0, subd5_0 q = true := by
  unfold blkd5_0_0
  exact List.forall_mem_cons.2 ⟨subd5_0_0, List.forall_mem_cons.2 ⟨subd5_0_1, List.forall_mem_cons.2 ⟨subd5_0_2, List.forall_mem_cons.2 ⟨subd5_0_3, List.forall_mem_cons.2 ⟨subd5_0_4, List.forall_mem_cons.2 ⟨subd5_0_5, List.forall_mem_cons.2 ⟨subd5_0_6, List.forall_mem_cons.2 ⟨subd5_0_7, List.forall_mem_cons.2 ⟨subd5_0_8, List.forall_mem_cons.2 ⟨subd5_0_9, List.forall_mem_cons.2 ⟨subd5_0_10, List.forall_mem_cons.2 ⟨subd5_0_11, List.forall_mem_cons.2 ⟨subd5_0_12, List.forall_mem_cons.2 ⟨subd5_0_13, List.forall_mem_cons.2 ⟨subd5_0_14, List.forall_mem_cons.2 ⟨subd5_0_15, List.forall_mem_cons.2 ⟨subd5_0_16, List.forall_mem_cons.2 ⟨subd5_0_17, List.forall_mem_cons.2 ⟨subd5_0_18, List.forall_mem_cons.2 ⟨subd5_0_19, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd5_1 : ldCheck G d5_1.U d5_1.ms ldd5_1 = true := by decide +kernel
theorem pre_okd5_1 : subPre G cell5 d5_1 = true := by decide +kernel
theorem subd5_1_0 : subd5_1 [] = true := by decide +kernel
theorem sbd5_1_0 : ∀ q ∈ blkd5_1_0, subd5_1 q = true := by
  unfold blkd5_1_0
  exact List.forall_mem_cons.2 ⟨subd5_1_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C049
