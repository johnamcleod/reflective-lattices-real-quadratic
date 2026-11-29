import ReflectZphi.Data.Cert3.C003.Base

namespace ReflectZphi.Data.Cert3.C003

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd0_0 : ldCheck G d0_0.U d0_0.ms ldd0_0 = true := by decide +kernel
theorem pre_okd0_0 : subPre G cell0 d0_0 = true := by decide +kernel
theorem subd0_0_0 : subd0_0 [-3] = true := by decide +kernel
theorem subd0_0_1 : subd0_0 [-2] = true := by decide +kernel
theorem subd0_0_2 : subd0_0 [-1, -4] = true := by decide +kernel
theorem subd0_0_3 : subd0_0 [-1, -3] = true := by decide +kernel
theorem subd0_0_4 : subd0_0 [-1, -2] = true := by decide +kernel
theorem subd0_0_5 : subd0_0 [-1, -1] = true := by decide +kernel
theorem subd0_0_6 : subd0_0 [-1, 0] = true := by decide +kernel
theorem subd0_0_7 : subd0_0 [-1, 1] = true := by decide +kernel
theorem subd0_0_8 : subd0_0 [-1, 2] = true := by decide +kernel
theorem subd0_0_9 : subd0_0 [0, -4] = true := by decide +kernel
theorem subd0_0_10 : subd0_0 [0, -3] = true := by decide +kernel
theorem subd0_0_11 : subd0_0 [0, -2] = true := by decide +kernel
theorem subd0_0_12 : subd0_0 [0, -1] = true := by decide +kernel
theorem subd0_0_13 : subd0_0 [0, 0] = true := by decide +kernel
theorem subd0_0_14 : subd0_0 [0, 1] = true := by decide +kernel
theorem subd0_0_15 : subd0_0 [0, 2] = true := by decide +kernel
theorem subd0_0_16 : subd0_0 [0, 3] = true := by decide +kernel
theorem subd0_0_17 : subd0_0 [1, -3] = true := by decide +kernel
theorem subd0_0_18 : subd0_0 [1, -2] = true := by decide +kernel
theorem subd0_0_19 : subd0_0 [1, -1] = true := by decide +kernel
theorem subd0_0_20 : subd0_0 [1, 0] = true := by decide +kernel
theorem subd0_0_21 : subd0_0 [1, 1] = true := by decide +kernel
theorem subd0_0_22 : subd0_0 [1, 2] = true := by decide +kernel
theorem subd0_0_23 : subd0_0 [1, 3] = true := by decide +kernel
theorem subd0_0_24 : subd0_0 [2] = true := by decide +kernel
theorem subd0_0_25 : subd0_0 [3] = true := by decide +kernel
theorem sbd0_0_0 : ∀ q ∈ blkd0_0_0, subd0_0 q = true := by
  unfold blkd0_0_0
  exact List.forall_mem_cons.2 ⟨subd0_0_0, List.forall_mem_cons.2 ⟨subd0_0_1, List.forall_mem_cons.2 ⟨subd0_0_2, List.forall_mem_cons.2 ⟨subd0_0_3, List.forall_mem_cons.2 ⟨subd0_0_4, List.forall_mem_cons.2 ⟨subd0_0_5, List.forall_mem_cons.2 ⟨subd0_0_6, List.forall_mem_cons.2 ⟨subd0_0_7, List.forall_mem_cons.2 ⟨subd0_0_8, List.forall_mem_cons.2 ⟨subd0_0_9, List.forall_mem_cons.2 ⟨subd0_0_10, List.forall_mem_cons.2 ⟨subd0_0_11, List.forall_mem_cons.2 ⟨subd0_0_12, List.forall_mem_cons.2 ⟨subd0_0_13, List.forall_mem_cons.2 ⟨subd0_0_14, List.forall_mem_cons.2 ⟨subd0_0_15, List.forall_mem_cons.2 ⟨subd0_0_16, List.forall_mem_cons.2 ⟨subd0_0_17, List.forall_mem_cons.2 ⟨subd0_0_18, List.forall_mem_cons.2 ⟨subd0_0_19, List.forall_mem_cons.2 ⟨subd0_0_20, List.forall_mem_cons.2 ⟨subd0_0_21, List.forall_mem_cons.2 ⟨subd0_0_22, List.forall_mem_cons.2 ⟨subd0_0_23, List.forall_mem_cons.2 ⟨subd0_0_24, List.forall_mem_cons.2 ⟨subd0_0_25, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd0_1 : ldCheck G d0_1.U d0_1.ms ldd0_1 = true := by decide +kernel
theorem pre_okd0_1 : subPre G cell0 d0_1 = true := by decide +kernel
theorem subd0_1_0 : subd0_1 [-2] = true := by decide +kernel
theorem subd0_1_1 : subd0_1 [-1] = true := by decide +kernel
theorem subd0_1_2 : subd0_1 [0] = true := by decide +kernel
theorem subd0_1_3 : subd0_1 [1] = true := by decide +kernel
theorem subd0_1_4 : subd0_1 [2] = true := by decide +kernel
theorem sbd0_1_0 : ∀ q ∈ blkd0_1_0, subd0_1 q = true := by
  unfold blkd0_1_0
  exact List.forall_mem_cons.2 ⟨subd0_1_0, List.forall_mem_cons.2 ⟨subd0_1_1, List.forall_mem_cons.2 ⟨subd0_1_2, List.forall_mem_cons.2 ⟨subd0_1_3, List.forall_mem_cons.2 ⟨subd0_1_4, List.forall_mem_nil _⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C003
