import ReflectZphi.Data.Cert3.C074.Base

namespace ReflectZphi.Data.Cert3.C074

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd2_7 : ldCheck G d2_7.U d2_7.ms ldd2_7 = true := by decide +kernel
theorem pre_okd2_7 : subPre G cell2 d2_7 = true := by decide +kernel
theorem subd2_7_0 : subd2_7 [] = true := by decide +kernel
theorem sbd2_7_0 : ∀ q ∈ blkd2_7_0, subd2_7 q = true := by
  unfold blkd2_7_0
  exact List.forall_mem_cons.2 ⟨subd2_7_0, List.forall_mem_nil _⟩
theorem ld_okd2_8 : ldCheck G d2_8.U d2_8.ms ldd2_8 = true := by decide +kernel
theorem pre_okd2_8 : subPre G cell2 d2_8 = true := by decide +kernel
theorem subd2_8_0 : subd2_8 [] = true := by decide +kernel
theorem sbd2_8_0 : ∀ q ∈ blkd2_8_0, subd2_8 q = true := by
  unfold blkd2_8_0
  exact List.forall_mem_cons.2 ⟨subd2_8_0, List.forall_mem_nil _⟩
theorem ld_okd2_9 : ldCheck G d2_9.U d2_9.ms ldd2_9 = true := by decide +kernel
theorem pre_okd2_9 : subPre G cell2 d2_9 = true := by decide +kernel
theorem subd2_9_0 : subd2_9 [] = true := by decide +kernel
theorem sbd2_9_0 : ∀ q ∈ blkd2_9_0, subd2_9 q = true := by
  unfold blkd2_9_0
  exact List.forall_mem_cons.2 ⟨subd2_9_0, List.forall_mem_nil _⟩
theorem ld_okd2_10 : ldCheck G d2_10.U d2_10.ms ldd2_10 = true := by decide +kernel
theorem pre_okd2_10 : subPre G cell2 d2_10 = true := by decide +kernel
theorem subd2_10_0 : subd2_10 [] = true := by decide +kernel
theorem sbd2_10_0 : ∀ q ∈ blkd2_10_0, subd2_10 q = true := by
  unfold blkd2_10_0
  exact List.forall_mem_cons.2 ⟨subd2_10_0, List.forall_mem_nil _⟩
theorem ld_okd2_11 : ldCheck G d2_11.U d2_11.ms ldd2_11 = true := by decide +kernel
theorem pre_okd2_11 : subPre G cell2 d2_11 = true := by decide +kernel
theorem subd2_11_0 : subd2_11 [] = true := by decide +kernel
theorem sbd2_11_0 : ∀ q ∈ blkd2_11_0, subd2_11 q = true := by
  unfold blkd2_11_0
  exact List.forall_mem_cons.2 ⟨subd2_11_0, List.forall_mem_nil _⟩
theorem ld_okd2_12 : ldCheck G d2_12.U d2_12.ms ldd2_12 = true := by decide +kernel
theorem pre_okd2_12 : subPre G cell2 d2_12 = true := by decide +kernel
theorem subd2_12_0 : subd2_12 [] = true := by decide +kernel
theorem sbd2_12_0 : ∀ q ∈ blkd2_12_0, subd2_12 q = true := by
  unfold blkd2_12_0
  exact List.forall_mem_cons.2 ⟨subd2_12_0, List.forall_mem_nil _⟩
theorem ld_okd2_13 : ldCheck G d2_13.U d2_13.ms ldd2_13 = true := by decide +kernel
theorem pre_okd2_13 : subPre G cell2 d2_13 = true := by decide +kernel
theorem subd2_13_0 : subd2_13 [-2] = true := by decide +kernel
theorem subd2_13_1 : subd2_13 [-1] = true := by decide +kernel
theorem subd2_13_2 : subd2_13 [0] = true := by decide +kernel
theorem subd2_13_3 : subd2_13 [1] = true := by decide +kernel
theorem subd2_13_4 : subd2_13 [2] = true := by decide +kernel
theorem sbd2_13_0 : ∀ q ∈ blkd2_13_0, subd2_13 q = true := by
  unfold blkd2_13_0
  exact List.forall_mem_cons.2 ⟨subd2_13_0, List.forall_mem_cons.2 ⟨subd2_13_1, List.forall_mem_cons.2 ⟨subd2_13_2, List.forall_mem_cons.2 ⟨subd2_13_3, List.forall_mem_cons.2 ⟨subd2_13_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd2_14 : ldCheck G d2_14.U d2_14.ms ldd2_14 = true := by decide +kernel
theorem pre_okd2_14 : subPre G cell2 d2_14 = true := by decide +kernel
theorem subd2_14_0 : subd2_14 [-1] = true := by decide +kernel
theorem subd2_14_1 : subd2_14 [0] = true := by decide +kernel
theorem subd2_14_2 : subd2_14 [1] = true := by decide +kernel
theorem sbd2_14_0 : ∀ q ∈ blkd2_14_0, subd2_14 q = true := by
  unfold blkd2_14_0
  exact List.forall_mem_cons.2 ⟨subd2_14_0, List.forall_mem_cons.2 ⟨subd2_14_1, List.forall_mem_cons.2 ⟨subd2_14_2, List.forall_mem_nil _⟩⟩⟩

end ReflectZphi.Data.Cert3.C074
