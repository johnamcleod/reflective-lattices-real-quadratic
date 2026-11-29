import ReflectZphi.Data.Cert3.C046.Base

namespace ReflectZphi.Data.Cert3.C046

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd2_1 : ldCheck G d2_1.U d2_1.ms ldd2_1 = true := by decide +kernel
theorem pre_okd2_1 : subPre G cell2 d2_1 = true := by decide +kernel
theorem subd2_1_0 : subd2_1 [-2] = true := by decide +kernel
theorem subd2_1_1 : subd2_1 [-1, -3] = true := by decide +kernel
theorem subd2_1_2 : subd2_1 [-1, -2] = true := by decide +kernel
theorem subd2_1_3 : subd2_1 [-1, -1] = true := by decide +kernel
theorem subd2_1_4 : subd2_1 [-1, 0] = true := by decide +kernel
theorem subd2_1_5 : subd2_1 [-1, 1] = true := by decide +kernel
theorem subd2_1_6 : subd2_1 [-1, 2] = true := by decide +kernel
theorem subd2_1_7 : subd2_1 [0, -4] = true := by decide +kernel
theorem subd2_1_8 : subd2_1 [0, -3] = true := by decide +kernel
theorem subd2_1_9 : subd2_1 [0, -2] = true := by decide +kernel
theorem subd2_1_10 : subd2_1 [0, -1] = true := by decide +kernel
theorem subd2_1_11 : subd2_1 [0, 0] = true := by decide +kernel
theorem subd2_1_12 : subd2_1 [0, 1] = true := by decide +kernel
theorem subd2_1_13 : subd2_1 [0, 2] = true := by decide +kernel
theorem subd2_1_14 : subd2_1 [0, 3] = true := by decide +kernel
theorem subd2_1_15 : subd2_1 [1, -3] = true := by decide +kernel
theorem subd2_1_16 : subd2_1 [1, -2] = true := by decide +kernel
theorem subd2_1_17 : subd2_1 [1, -1] = true := by decide +kernel
theorem subd2_1_18 : subd2_1 [1, 0] = true := by decide +kernel
theorem subd2_1_19 : subd2_1 [1, 1] = true := by decide +kernel
theorem subd2_1_20 : subd2_1 [1, 2] = true := by decide +kernel
theorem subd2_1_21 : subd2_1 [2] = true := by decide +kernel
theorem sbd2_1_0 : ∀ q ∈ blkd2_1_0, subd2_1 q = true := by
  unfold blkd2_1_0
  exact List.forall_mem_cons.2 ⟨subd2_1_0, List.forall_mem_cons.2 ⟨subd2_1_1, List.forall_mem_cons.2 ⟨subd2_1_2, List.forall_mem_cons.2 ⟨subd2_1_3, List.forall_mem_cons.2 ⟨subd2_1_4, List.forall_mem_cons.2 ⟨subd2_1_5, List.forall_mem_cons.2 ⟨subd2_1_6, List.forall_mem_cons.2 ⟨subd2_1_7, List.forall_mem_cons.2 ⟨subd2_1_8, List.forall_mem_cons.2 ⟨subd2_1_9, List.forall_mem_cons.2 ⟨subd2_1_10, List.forall_mem_cons.2 ⟨subd2_1_11, List.forall_mem_cons.2 ⟨subd2_1_12, List.forall_mem_cons.2 ⟨subd2_1_13, List.forall_mem_cons.2 ⟨subd2_1_14, List.forall_mem_cons.2 ⟨subd2_1_15, List.forall_mem_cons.2 ⟨subd2_1_16, List.forall_mem_cons.2 ⟨subd2_1_17, List.forall_mem_cons.2 ⟨subd2_1_18, List.forall_mem_cons.2 ⟨subd2_1_19, List.forall_mem_cons.2 ⟨subd2_1_20, List.forall_mem_cons.2 ⟨subd2_1_21, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd2_2 : ldCheck G d2_2.U d2_2.ms ldd2_2 = true := by decide +kernel
theorem pre_okd2_2 : subPre G cell2 d2_2 = true := by decide +kernel
theorem subd2_2_0 : subd2_2 [-2] = true := by decide +kernel
theorem subd2_2_1 : subd2_2 [-1] = true := by decide +kernel
theorem subd2_2_2 : subd2_2 [0, -3] = true := by decide +kernel
theorem subd2_2_3 : subd2_2 [0, -2] = true := by decide +kernel
theorem subd2_2_4 : subd2_2 [0, -1] = true := by decide +kernel
theorem subd2_2_5 : subd2_2 [0, 0] = true := by decide +kernel
theorem subd2_2_6 : subd2_2 [0, 1] = true := by decide +kernel
theorem subd2_2_7 : subd2_2 [0, 2] = true := by decide +kernel
theorem subd2_2_8 : subd2_2 [1] = true := by decide +kernel
theorem subd2_2_9 : subd2_2 [2] = true := by decide +kernel
theorem sbd2_2_0 : ∀ q ∈ blkd2_2_0, subd2_2 q = true := by
  unfold blkd2_2_0
  exact List.forall_mem_cons.2 ⟨subd2_2_0, List.forall_mem_cons.2 ⟨subd2_2_1, List.forall_mem_cons.2 ⟨subd2_2_2, List.forall_mem_cons.2 ⟨subd2_2_3, List.forall_mem_cons.2 ⟨subd2_2_4, List.forall_mem_cons.2 ⟨subd2_2_5, List.forall_mem_cons.2 ⟨subd2_2_6, List.forall_mem_cons.2 ⟨subd2_2_7, List.forall_mem_cons.2 ⟨subd2_2_8, List.forall_mem_cons.2 ⟨subd2_2_9, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C046
