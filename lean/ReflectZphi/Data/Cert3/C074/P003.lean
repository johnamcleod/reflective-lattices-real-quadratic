import ReflectZphi.Data.Cert3.C074.Base

namespace ReflectZphi.Data.Cert3.C074

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd1_8 : ldCheck G d1_8.U d1_8.ms ldd1_8 = true := by decide +kernel
theorem pre_okd1_8 : subPre G cell1 d1_8 = true := by decide +kernel
theorem subd1_8_0 : subd1_8 [] = true := by decide +kernel
theorem sbd1_8_0 : ∀ q ∈ blkd1_8_0, subd1_8 q = true := by
  unfold blkd1_8_0
  exact List.forall_mem_cons.2 ⟨subd1_8_0, List.forall_mem_nil _⟩
theorem ld_okd1_9 : ldCheck G d1_9.U d1_9.ms ldd1_9 = true := by decide +kernel
theorem pre_okd1_9 : subPre G cell1 d1_9 = true := by decide +kernel
theorem subd1_9_0 : subd1_9 [] = true := by decide +kernel
theorem sbd1_9_0 : ∀ q ∈ blkd1_9_0, subd1_9 q = true := by
  unfold blkd1_9_0
  exact List.forall_mem_cons.2 ⟨subd1_9_0, List.forall_mem_nil _⟩
theorem ld_okd1_10 : ldCheck G d1_10.U d1_10.ms ldd1_10 = true := by decide +kernel
theorem pre_okd1_10 : subPre G cell1 d1_10 = true := by decide +kernel
theorem subd1_10_0 : subd1_10 [] = true := by decide +kernel
theorem sbd1_10_0 : ∀ q ∈ blkd1_10_0, subd1_10 q = true := by
  unfold blkd1_10_0
  exact List.forall_mem_cons.2 ⟨subd1_10_0, List.forall_mem_nil _⟩
theorem ld_okd1_11 : ldCheck G d1_11.U d1_11.ms ldd1_11 = true := by decide +kernel
theorem pre_okd1_11 : subPre G cell1 d1_11 = true := by decide +kernel
theorem subd1_11_0 : subd1_11 [] = true := by decide +kernel
theorem sbd1_11_0 : ∀ q ∈ blkd1_11_0, subd1_11 q = true := by
  unfold blkd1_11_0
  exact List.forall_mem_cons.2 ⟨subd1_11_0, List.forall_mem_nil _⟩
theorem ld_okd1_12 : ldCheck G d1_12.U d1_12.ms ldd1_12 = true := by decide +kernel
theorem pre_okd1_12 : subPre G cell1 d1_12 = true := by decide +kernel
theorem subd1_12_0 : subd1_12 [] = true := by decide +kernel
theorem sbd1_12_0 : ∀ q ∈ blkd1_12_0, subd1_12 q = true := by
  unfold blkd1_12_0
  exact List.forall_mem_cons.2 ⟨subd1_12_0, List.forall_mem_nil _⟩
theorem ld_okd1_13 : ldCheck G d1_13.U d1_13.ms ldd1_13 = true := by decide +kernel
theorem pre_okd1_13 : subPre G cell1 d1_13 = true := by decide +kernel
theorem subd1_13_0 : subd1_13 [-2] = true := by decide +kernel
theorem subd1_13_1 : subd1_13 [-1] = true := by decide +kernel
theorem subd1_13_2 : subd1_13 [0] = true := by decide +kernel
theorem subd1_13_3 : subd1_13 [1] = true := by decide +kernel
theorem subd1_13_4 : subd1_13 [2] = true := by decide +kernel
theorem sbd1_13_0 : ∀ q ∈ blkd1_13_0, subd1_13 q = true := by
  unfold blkd1_13_0
  exact List.forall_mem_cons.2 ⟨subd1_13_0, List.forall_mem_cons.2 ⟨subd1_13_1, List.forall_mem_cons.2 ⟨subd1_13_2, List.forall_mem_cons.2 ⟨subd1_13_3, List.forall_mem_cons.2 ⟨subd1_13_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd1_14 : ldCheck G d1_14.U d1_14.ms ldd1_14 = true := by decide +kernel
theorem pre_okd1_14 : subPre G cell1 d1_14 = true := by decide +kernel
theorem subd1_14_0 : subd1_14 [-1] = true := by decide +kernel
theorem subd1_14_1 : subd1_14 [0] = true := by decide +kernel
theorem subd1_14_2 : subd1_14 [1] = true := by decide +kernel
theorem sbd1_14_0 : ∀ q ∈ blkd1_14_0, subd1_14 q = true := by
  unfold blkd1_14_0
  exact List.forall_mem_cons.2 ⟨subd1_14_0, List.forall_mem_cons.2 ⟨subd1_14_1, List.forall_mem_cons.2 ⟨subd1_14_2, List.forall_mem_nil _⟩⟩⟩
theorem ld_okd1_15 : ldCheck G d1_15.U d1_15.ms ldd1_15 = true := by decide +kernel
theorem pre_okd1_15 : subPre G cell1 d1_15 = true := by decide +kernel
theorem subd1_15_0 : subd1_15 [] = true := by decide +kernel
theorem sbd1_15_0 : ∀ q ∈ blkd1_15_0, subd1_15 q = true := by
  unfold blkd1_15_0
  exact List.forall_mem_cons.2 ⟨subd1_15_0, List.forall_mem_nil _⟩
theorem ld_okd1_16 : ldCheck G d1_16.U d1_16.ms ldd1_16 = true := by decide +kernel
theorem pre_okd1_16 : subPre G cell1 d1_16 = true := by decide +kernel
theorem subd1_16_0 : subd1_16 [] = true := by decide +kernel
theorem sbd1_16_0 : ∀ q ∈ blkd1_16_0, subd1_16 q = true := by
  unfold blkd1_16_0
  exact List.forall_mem_cons.2 ⟨subd1_16_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C074
