import ReflectZphi.Data.Cert3.C062.Base

namespace ReflectZphi.Data.Cert3.C062

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd2_3 : ldCheck G d2_3.U d2_3.ms ldd2_3 = true := by decide +kernel
theorem pre_okd2_3 : subPre G cell2 d2_3 = true := by decide +kernel
theorem subd2_3_0 : subd2_3 [] = true := by decide +kernel
theorem sbd2_3_0 : ∀ q ∈ blkd2_3_0, subd2_3 q = true := by
  unfold blkd2_3_0
  exact List.forall_mem_cons.2 ⟨subd2_3_0, List.forall_mem_nil _⟩
theorem ld_okd2_4 : ldCheck G d2_4.U d2_4.ms ldd2_4 = true := by decide +kernel
theorem pre_okd2_4 : subPre G cell2 d2_4 = true := by decide +kernel
theorem subd2_4_0 : subd2_4 [-2] = true := by decide +kernel
theorem subd2_4_1 : subd2_4 [-1] = true := by decide +kernel
theorem subd2_4_2 : subd2_4 [0] = true := by decide +kernel
theorem subd2_4_3 : subd2_4 [1] = true := by decide +kernel
theorem subd2_4_4 : subd2_4 [2] = true := by decide +kernel
theorem sbd2_4_0 : ∀ q ∈ blkd2_4_0, subd2_4 q = true := by
  unfold blkd2_4_0
  exact List.forall_mem_cons.2 ⟨subd2_4_0, List.forall_mem_cons.2 ⟨subd2_4_1, List.forall_mem_cons.2 ⟨subd2_4_2, List.forall_mem_cons.2 ⟨subd2_4_3, List.forall_mem_cons.2 ⟨subd2_4_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd2_5 : ldCheck G d2_5.U d2_5.ms ldd2_5 = true := by decide +kernel
theorem pre_okd2_5 : subPre G cell2 d2_5 = true := by decide +kernel
theorem subd2_5_0 : subd2_5 [-2] = true := by decide +kernel
theorem subd2_5_1 : subd2_5 [-1, -3] = true := by decide +kernel
theorem subd2_5_2 : subd2_5 [-1, -2] = true := by decide +kernel
theorem subd2_5_3 : subd2_5 [-1, -1] = true := by decide +kernel
theorem subd2_5_4 : subd2_5 [-1, 0] = true := by decide +kernel
theorem subd2_5_5 : subd2_5 [-1, 1] = true := by decide +kernel
theorem subd2_5_6 : subd2_5 [-1, 2] = true := by decide +kernel
theorem subd2_5_7 : subd2_5 [0, -3] = true := by decide +kernel
theorem subd2_5_8 : subd2_5 [0, -2] = true := by decide +kernel
theorem subd2_5_9 : subd2_5 [0, -1] = true := by decide +kernel
theorem subd2_5_10 : subd2_5 [0, 0] = true := by decide +kernel
theorem subd2_5_11 : subd2_5 [0, 1] = true := by decide +kernel
theorem subd2_5_12 : subd2_5 [0, 2] = true := by decide +kernel
theorem subd2_5_13 : subd2_5 [1, -3] = true := by decide +kernel
theorem subd2_5_14 : subd2_5 [1, -2] = true := by decide +kernel
theorem subd2_5_15 : subd2_5 [1, -1] = true := by decide +kernel
theorem subd2_5_16 : subd2_5 [1, 0] = true := by decide +kernel
theorem subd2_5_17 : subd2_5 [1, 1] = true := by decide +kernel
theorem subd2_5_18 : subd2_5 [1, 2] = true := by decide +kernel
theorem subd2_5_19 : subd2_5 [2] = true := by decide +kernel
theorem sbd2_5_0 : ∀ q ∈ blkd2_5_0, subd2_5 q = true := by
  unfold blkd2_5_0
  exact List.forall_mem_cons.2 ⟨subd2_5_0, List.forall_mem_cons.2 ⟨subd2_5_1, List.forall_mem_cons.2 ⟨subd2_5_2, List.forall_mem_cons.2 ⟨subd2_5_3, List.forall_mem_cons.2 ⟨subd2_5_4, List.forall_mem_cons.2 ⟨subd2_5_5, List.forall_mem_cons.2 ⟨subd2_5_6, List.forall_mem_cons.2 ⟨subd2_5_7, List.forall_mem_cons.2 ⟨subd2_5_8, List.forall_mem_cons.2 ⟨subd2_5_9, List.forall_mem_cons.2 ⟨subd2_5_10, List.forall_mem_cons.2 ⟨subd2_5_11, List.forall_mem_cons.2 ⟨subd2_5_12, List.forall_mem_cons.2 ⟨subd2_5_13, List.forall_mem_cons.2 ⟨subd2_5_14, List.forall_mem_cons.2 ⟨subd2_5_15, List.forall_mem_cons.2 ⟨subd2_5_16, List.forall_mem_cons.2 ⟨subd2_5_17, List.forall_mem_cons.2 ⟨subd2_5_18, List.forall_mem_cons.2 ⟨subd2_5_19, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd2_6 : ldCheck G d2_6.U d2_6.ms ldd2_6 = true := by decide +kernel
theorem pre_okd2_6 : subPre G cell2 d2_6 = true := by decide +kernel
theorem subd2_6_0 : subd2_6 [] = true := by decide +kernel
theorem sbd2_6_0 : ∀ q ∈ blkd2_6_0, subd2_6 q = true := by
  unfold blkd2_6_0
  exact List.forall_mem_cons.2 ⟨subd2_6_0, List.forall_mem_nil _⟩
theorem ld_okd3_0 : ldCheck G d3_0.U d3_0.ms ldd3_0 = true := by decide +kernel
theorem pre_okd3_0 : subPre G cell3 d3_0 = true := by decide +kernel
theorem subd3_0_0 : subd3_0 [] = true := by decide +kernel
theorem sbd3_0_0 : ∀ q ∈ blkd3_0_0, subd3_0 q = true := by
  unfold blkd3_0_0
  exact List.forall_mem_cons.2 ⟨subd3_0_0, List.forall_mem_nil _⟩
theorem ld_okd3_1 : ldCheck G d3_1.U d3_1.ms ldd3_1 = true := by decide +kernel
theorem pre_okd3_1 : subPre G cell3 d3_1 = true := by decide +kernel
theorem subd3_1_0 : subd3_1 [] = true := by decide +kernel
theorem sbd3_1_0 : ∀ q ∈ blkd3_1_0, subd3_1 q = true := by
  unfold blkd3_1_0
  exact List.forall_mem_cons.2 ⟨subd3_1_0, List.forall_mem_nil _⟩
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

end ReflectZphi.Data.Cert3.C062
