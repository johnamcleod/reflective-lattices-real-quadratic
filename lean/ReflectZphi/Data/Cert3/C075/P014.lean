import ReflectZphi.Data.Cert3.C075.Base

namespace ReflectZphi.Data.Cert3.C075

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd8_10 : ldCheck G d8_10.U d8_10.ms ldd8_10 = true := by decide +kernel
theorem pre_okd8_10 : subPre G cell8 d8_10 = true := by decide +kernel
theorem subd8_10_0 : subd8_10 [] = true := by decide +kernel
theorem sbd8_10_0 : ∀ q ∈ blkd8_10_0, subd8_10 q = true := by
  unfold blkd8_10_0
  exact List.forall_mem_cons.2 ⟨subd8_10_0, List.forall_mem_nil _⟩
theorem ld_okd8_11 : ldCheck G d8_11.U d8_11.ms ldd8_11 = true := by decide +kernel
theorem pre_okd8_11 : subPre G cell8 d8_11 = true := by decide +kernel
theorem subd8_11_0 : subd8_11 [] = true := by decide +kernel
theorem sbd8_11_0 : ∀ q ∈ blkd8_11_0, subd8_11 q = true := by
  unfold blkd8_11_0
  exact List.forall_mem_cons.2 ⟨subd8_11_0, List.forall_mem_nil _⟩
theorem ld_okd8_12 : ldCheck G d8_12.U d8_12.ms ldd8_12 = true := by decide +kernel
theorem pre_okd8_12 : subPre G cell8 d8_12 = true := by decide +kernel
theorem subd8_12_0 : subd8_12 [] = true := by decide +kernel
theorem sbd8_12_0 : ∀ q ∈ blkd8_12_0, subd8_12 q = true := by
  unfold blkd8_12_0
  exact List.forall_mem_cons.2 ⟨subd8_12_0, List.forall_mem_nil _⟩
theorem ld_okd8_13 : ldCheck G d8_13.U d8_13.ms ldd8_13 = true := by decide +kernel
theorem pre_okd8_13 : subPre G cell8 d8_13 = true := by decide +kernel
theorem subd8_13_0 : subd8_13 [-2] = true := by decide +kernel
theorem subd8_13_1 : subd8_13 [-1] = true := by decide +kernel
theorem subd8_13_2 : subd8_13 [0] = true := by decide +kernel
theorem subd8_13_3 : subd8_13 [1] = true := by decide +kernel
theorem subd8_13_4 : subd8_13 [2] = true := by decide +kernel
theorem sbd8_13_0 : ∀ q ∈ blkd8_13_0, subd8_13 q = true := by
  unfold blkd8_13_0
  exact List.forall_mem_cons.2 ⟨subd8_13_0, List.forall_mem_cons.2 ⟨subd8_13_1, List.forall_mem_cons.2 ⟨subd8_13_2, List.forall_mem_cons.2 ⟨subd8_13_3, List.forall_mem_cons.2 ⟨subd8_13_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd9_0 : ldCheck G d9_0.U d9_0.ms ldd9_0 = true := by decide +kernel
theorem pre_okd9_0 : subPre G cell9 d9_0 = true := by decide +kernel
theorem subd9_0_0 : subd9_0 [] = true := by decide +kernel
theorem sbd9_0_0 : ∀ q ∈ blkd9_0_0, subd9_0 q = true := by
  unfold blkd9_0_0
  exact List.forall_mem_cons.2 ⟨subd9_0_0, List.forall_mem_nil _⟩
theorem ld_okd9_1 : ldCheck G d9_1.U d9_1.ms ldd9_1 = true := by decide +kernel
theorem pre_okd9_1 : subPre G cell9 d9_1 = true := by decide +kernel
theorem subd9_1_0 : subd9_1 [] = true := by decide +kernel
theorem sbd9_1_0 : ∀ q ∈ blkd9_1_0, subd9_1 q = true := by
  unfold blkd9_1_0
  exact List.forall_mem_cons.2 ⟨subd9_1_0, List.forall_mem_nil _⟩
theorem ld_okd9_2 : ldCheck G d9_2.U d9_2.ms ldd9_2 = true := by decide +kernel
theorem pre_okd9_2 : subPre G cell9 d9_2 = true := by decide +kernel
theorem subd9_2_0 : subd9_2 [] = true := by decide +kernel
theorem sbd9_2_0 : ∀ q ∈ blkd9_2_0, subd9_2 q = true := by
  unfold blkd9_2_0
  exact List.forall_mem_cons.2 ⟨subd9_2_0, List.forall_mem_nil _⟩
theorem ld_okd9_3 : ldCheck G d9_3.U d9_3.ms ldd9_3 = true := by decide +kernel
theorem pre_okd9_3 : subPre G cell9 d9_3 = true := by decide +kernel
theorem subd9_3_0 : subd9_3 [] = true := by decide +kernel
theorem sbd9_3_0 : ∀ q ∈ blkd9_3_0, subd9_3 q = true := by
  unfold blkd9_3_0
  exact List.forall_mem_cons.2 ⟨subd9_3_0, List.forall_mem_nil _⟩
theorem ld_okd9_4 : ldCheck G d9_4.U d9_4.ms ldd9_4 = true := by decide +kernel
theorem pre_okd9_4 : subPre G cell9 d9_4 = true := by decide +kernel

end ReflectZphi.Data.Cert3.C075
