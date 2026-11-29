import ReflectZphi.Data.Cert3.C077.Base

namespace ReflectZphi.Data.Cert3.C077

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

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
theorem ld_okd6_5 : ldCheck G d6_5.U d6_5.ms ldd6_5 = true := by decide +kernel
theorem pre_okd6_5 : subPre G cell6 d6_5 = true := by decide +kernel
theorem subd6_5_0 : subd6_5 [-2] = true := by decide +kernel
theorem subd6_5_1 : subd6_5 [-1] = true := by decide +kernel
theorem subd6_5_2 : subd6_5 [0] = true := by decide +kernel
theorem subd6_5_3 : subd6_5 [1] = true := by decide +kernel
theorem subd6_5_4 : subd6_5 [2] = true := by decide +kernel
theorem sbd6_5_0 : ∀ q ∈ blkd6_5_0, subd6_5 q = true := by
  unfold blkd6_5_0
  exact List.forall_mem_cons.2 ⟨subd6_5_0, List.forall_mem_cons.2 ⟨subd6_5_1, List.forall_mem_cons.2 ⟨subd6_5_2, List.forall_mem_cons.2 ⟨subd6_5_3, List.forall_mem_cons.2 ⟨subd6_5_4, List.forall_mem_nil _⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C077
