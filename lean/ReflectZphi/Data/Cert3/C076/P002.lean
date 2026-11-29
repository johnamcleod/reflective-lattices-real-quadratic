import ReflectZphi.Data.Cert3.C076.Base

namespace ReflectZphi.Data.Cert3.C076

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem subd6_0_0 : subd6_0 [-3] = true := by decide +kernel
theorem subd6_0_1 : subd6_0 [-2] = true := by decide +kernel
theorem subd6_0_2 : subd6_0 [-1, -4] = true := by decide +kernel
theorem subd6_0_3 : subd6_0 [-1, -3] = true := by decide +kernel
theorem subd6_0_4 : subd6_0 [-1, -2] = true := by decide +kernel
theorem subd6_0_5 : subd6_0 [-1, -1] = true := by decide +kernel
theorem subd6_0_6 : subd6_0 [-1, 0] = true := by decide +kernel
theorem subd6_0_7 : subd6_0 [-1, 1] = true := by decide +kernel
theorem subd6_0_8 : subd6_0 [-1, 2] = true := by decide +kernel
theorem subd6_0_9 : subd6_0 [0, -3] = true := by decide +kernel
theorem subd6_0_10 : subd6_0 [0, -2] = true := by decide +kernel
theorem subd6_0_11 : subd6_0 [0, -1] = true := by decide +kernel
theorem subd6_0_12 : subd6_0 [0, 0] = true := by decide +kernel
theorem subd6_0_13 : subd6_0 [0, 1] = true := by decide +kernel
theorem subd6_0_14 : subd6_0 [0, 2] = true := by decide +kernel
theorem subd6_0_15 : subd6_0 [1, -3] = true := by decide +kernel
theorem subd6_0_16 : subd6_0 [1, -2] = true := by decide +kernel
theorem subd6_0_17 : subd6_0 [1, -1] = true := by decide +kernel
theorem subd6_0_18 : subd6_0 [1, 0] = true := by decide +kernel
theorem subd6_0_19 : subd6_0 [1, 1] = true := by decide +kernel
theorem subd6_0_20 : subd6_0 [1, 2] = true := by decide +kernel
theorem subd6_0_21 : subd6_0 [1, 3] = true := by decide +kernel
theorem subd6_0_22 : subd6_0 [2] = true := by decide +kernel
theorem subd6_0_23 : subd6_0 [3] = true := by decide +kernel
theorem sbd6_0_0 : ∀ q ∈ blkd6_0_0, subd6_0 q = true := by
  unfold blkd6_0_0
  exact List.forall_mem_cons.2 ⟨subd6_0_0, List.forall_mem_cons.2 ⟨subd6_0_1, List.forall_mem_cons.2 ⟨subd6_0_2, List.forall_mem_cons.2 ⟨subd6_0_3, List.forall_mem_cons.2 ⟨subd6_0_4, List.forall_mem_cons.2 ⟨subd6_0_5, List.forall_mem_cons.2 ⟨subd6_0_6, List.forall_mem_cons.2 ⟨subd6_0_7, List.forall_mem_cons.2 ⟨subd6_0_8, List.forall_mem_cons.2 ⟨subd6_0_9, List.forall_mem_cons.2 ⟨subd6_0_10, List.forall_mem_cons.2 ⟨subd6_0_11, List.forall_mem_cons.2 ⟨subd6_0_12, List.forall_mem_cons.2 ⟨subd6_0_13, List.forall_mem_cons.2 ⟨subd6_0_14, List.forall_mem_cons.2 ⟨subd6_0_15, List.forall_mem_cons.2 ⟨subd6_0_16, List.forall_mem_cons.2 ⟨subd6_0_17, List.forall_mem_cons.2 ⟨subd6_0_18, List.forall_mem_cons.2 ⟨subd6_0_19, List.forall_mem_cons.2 ⟨subd6_0_20, List.forall_mem_cons.2 ⟨subd6_0_21, List.forall_mem_cons.2 ⟨subd6_0_22, List.forall_mem_cons.2 ⟨subd6_0_23, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd6_1 : ldCheck G d6_1.U d6_1.ms ldd6_1 = true := by decide +kernel
theorem pre_okd6_1 : subPre G cell6 d6_1 = true := by decide +kernel
theorem subd6_1_0 : subd6_1 [] = true := by decide +kernel
theorem sbd6_1_0 : ∀ q ∈ blkd6_1_0, subd6_1 q = true := by
  unfold blkd6_1_0
  exact List.forall_mem_cons.2 ⟨subd6_1_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C076
