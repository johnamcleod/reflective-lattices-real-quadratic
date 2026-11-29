import ReflectZphi.Data.Cert3.C030.Base

namespace ReflectZphi.Data.Cert3.C030

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd3_2 : ldCheck G d3_2.U d3_2.ms ldd3_2 = true := by decide +kernel
theorem pre_okd3_2 : subPre G cell3 d3_2 = true := by decide +kernel
theorem subd3_2_0 : subd3_2 [] = true := by decide +kernel
theorem sbd3_2_0 : ∀ q ∈ blkd3_2_0, subd3_2 q = true := by
  unfold blkd3_2_0
  exact List.forall_mem_cons.2 ⟨subd3_2_0, List.forall_mem_nil _⟩
theorem ld_okd3_3 : ldCheck G d3_3.U d3_3.ms ldd3_3 = true := by decide +kernel
theorem pre_okd3_3 : subPre G cell3 d3_3 = true := by decide +kernel
theorem subd3_3_0 : subd3_3 [] = true := by decide +kernel
theorem sbd3_3_0 : ∀ q ∈ blkd3_3_0, subd3_3 q = true := by
  unfold blkd3_3_0
  exact List.forall_mem_cons.2 ⟨subd3_3_0, List.forall_mem_nil _⟩
theorem ld_okd3_4 : ldCheck G d3_4.U d3_4.ms ldd3_4 = true := by decide +kernel
theorem pre_okd3_4 : subPre G cell3 d3_4 = true := by decide +kernel
theorem subd3_4_0 : subd3_4 [-2] = true := by decide +kernel
theorem subd3_4_1 : subd3_4 [-1, -3] = true := by decide +kernel
theorem subd3_4_2 : subd3_4 [-1, -2] = true := by decide +kernel
theorem subd3_4_3 : subd3_4 [-1, -1] = true := by decide +kernel
theorem subd3_4_4 : subd3_4 [-1, 0] = true := by decide +kernel
theorem subd3_4_5 : subd3_4 [-1, 1] = true := by decide +kernel
theorem subd3_4_6 : subd3_4 [-1, 2] = true := by decide +kernel
theorem subd3_4_7 : subd3_4 [-1, 3] = true := by decide +kernel
theorem subd3_4_8 : subd3_4 [0, -4] = true := by decide +kernel
theorem subd3_4_9 : subd3_4 [0, -3] = true := by decide +kernel
theorem subd3_4_10 : subd3_4 [0, -2] = true := by decide +kernel
theorem subd3_4_11 : subd3_4 [0, -1] = true := by decide +kernel
theorem subd3_4_12 : subd3_4 [0, 0] = true := by decide +kernel
theorem subd3_4_13 : subd3_4 [0, 1] = true := by decide +kernel
theorem subd3_4_14 : subd3_4 [0, 2] = true := by decide +kernel
theorem subd3_4_15 : subd3_4 [0, 3] = true := by decide +kernel
theorem subd3_4_16 : subd3_4 [1, -4] = true := by decide +kernel
theorem subd3_4_17 : subd3_4 [1, -3] = true := by decide +kernel
theorem subd3_4_18 : subd3_4 [1, -2] = true := by decide +kernel
theorem subd3_4_19 : subd3_4 [1, -1] = true := by decide +kernel
theorem subd3_4_20 : subd3_4 [1, 0] = true := by decide +kernel
theorem subd3_4_21 : subd3_4 [1, 1] = true := by decide +kernel
theorem subd3_4_22 : subd3_4 [1, 2] = true := by decide +kernel
theorem subd3_4_23 : subd3_4 [2] = true := by decide +kernel
theorem sbd3_4_0 : ∀ q ∈ blkd3_4_0, subd3_4 q = true := by
  unfold blkd3_4_0
  exact List.forall_mem_cons.2 ⟨subd3_4_0, List.forall_mem_cons.2 ⟨subd3_4_1, List.forall_mem_cons.2 ⟨subd3_4_2, List.forall_mem_cons.2 ⟨subd3_4_3, List.forall_mem_cons.2 ⟨subd3_4_4, List.forall_mem_cons.2 ⟨subd3_4_5, List.forall_mem_cons.2 ⟨subd3_4_6, List.forall_mem_cons.2 ⟨subd3_4_7, List.forall_mem_cons.2 ⟨subd3_4_8, List.forall_mem_cons.2 ⟨subd3_4_9, List.forall_mem_cons.2 ⟨subd3_4_10, List.forall_mem_cons.2 ⟨subd3_4_11, List.forall_mem_cons.2 ⟨subd3_4_12, List.forall_mem_cons.2 ⟨subd3_4_13, List.forall_mem_cons.2 ⟨subd3_4_14, List.forall_mem_cons.2 ⟨subd3_4_15, List.forall_mem_cons.2 ⟨subd3_4_16, List.forall_mem_cons.2 ⟨subd3_4_17, List.forall_mem_cons.2 ⟨subd3_4_18, List.forall_mem_cons.2 ⟨subd3_4_19, List.forall_mem_cons.2 ⟨subd3_4_20, List.forall_mem_cons.2 ⟨subd3_4_21, List.forall_mem_cons.2 ⟨subd3_4_22, List.forall_mem_cons.2 ⟨subd3_4_23, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C030
