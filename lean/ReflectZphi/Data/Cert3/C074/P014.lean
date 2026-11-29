import ReflectZphi.Data.Cert3.C074.Base

namespace ReflectZphi.Data.Cert3.C074

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd6_11 : ldCheck G d6_11.U d6_11.ms ldd6_11 = true := by decide +kernel
theorem pre_okd6_11 : subPre G cell6 d6_11 = true := by decide +kernel
theorem subd6_11_0 : subd6_11 [] = true := by decide +kernel
theorem sbd6_11_0 : ∀ q ∈ blkd6_11_0, subd6_11 q = true := by
  unfold blkd6_11_0
  exact List.forall_mem_cons.2 ⟨subd6_11_0, List.forall_mem_nil _⟩
theorem ld_okd6_12 : ldCheck G d6_12.U d6_12.ms ldd6_12 = true := by decide +kernel
theorem pre_okd6_12 : subPre G cell6 d6_12 = true := by decide +kernel
theorem subd6_12_0 : subd6_12 [] = true := by decide +kernel
theorem sbd6_12_0 : ∀ q ∈ blkd6_12_0, subd6_12 q = true := by
  unfold blkd6_12_0
  exact List.forall_mem_cons.2 ⟨subd6_12_0, List.forall_mem_nil _⟩
theorem ld_okd6_13 : ldCheck G d6_13.U d6_13.ms ldd6_13 = true := by decide +kernel
theorem pre_okd6_13 : subPre G cell6 d6_13 = true := by decide +kernel
theorem subd6_13_0 : subd6_13 [-2] = true := by decide +kernel
theorem subd6_13_1 : subd6_13 [-1] = true := by decide +kernel
theorem subd6_13_2 : subd6_13 [0] = true := by decide +kernel
theorem subd6_13_3 : subd6_13 [1] = true := by decide +kernel
theorem subd6_13_4 : subd6_13 [2] = true := by decide +kernel
theorem sbd6_13_0 : ∀ q ∈ blkd6_13_0, subd6_13 q = true := by
  unfold blkd6_13_0
  exact List.forall_mem_cons.2 ⟨subd6_13_0, List.forall_mem_cons.2 ⟨subd6_13_1, List.forall_mem_cons.2 ⟨subd6_13_2, List.forall_mem_cons.2 ⟨subd6_13_3, List.forall_mem_cons.2 ⟨subd6_13_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd6_14 : ldCheck G d6_14.U d6_14.ms ldd6_14 = true := by decide +kernel
theorem pre_okd6_14 : subPre G cell6 d6_14 = true := by decide +kernel
theorem subd6_14_0 : subd6_14 [-1] = true := by decide +kernel
theorem subd6_14_1 : subd6_14 [0] = true := by decide +kernel
theorem subd6_14_2 : subd6_14 [1] = true := by decide +kernel
theorem sbd6_14_0 : ∀ q ∈ blkd6_14_0, subd6_14 q = true := by
  unfold blkd6_14_0
  exact List.forall_mem_cons.2 ⟨subd6_14_0, List.forall_mem_cons.2 ⟨subd6_14_1, List.forall_mem_cons.2 ⟨subd6_14_2, List.forall_mem_nil _⟩⟩⟩
theorem ld_okd6_15 : ldCheck G d6_15.U d6_15.ms ldd6_15 = true := by decide +kernel
theorem pre_okd6_15 : subPre G cell6 d6_15 = true := by decide +kernel
theorem subd6_15_0 : subd6_15 [-1] = true := by decide +kernel
theorem subd6_15_1 : subd6_15 [0] = true := by decide +kernel
theorem subd6_15_2 : subd6_15 [1] = true := by decide +kernel
theorem sbd6_15_0 : ∀ q ∈ blkd6_15_0, subd6_15 q = true := by
  unfold blkd6_15_0
  exact List.forall_mem_cons.2 ⟨subd6_15_0, List.forall_mem_cons.2 ⟨subd6_15_1, List.forall_mem_cons.2 ⟨subd6_15_2, List.forall_mem_nil _⟩⟩⟩
theorem ld_okd6_16 : ldCheck G d6_16.U d6_16.ms ldd6_16 = true := by decide +kernel
theorem pre_okd6_16 : subPre G cell6 d6_16 = true := by decide +kernel
theorem subd6_16_0 : subd6_16 [] = true := by decide +kernel
theorem sbd6_16_0 : ∀ q ∈ blkd6_16_0, subd6_16 q = true := by
  unfold blkd6_16_0
  exact List.forall_mem_cons.2 ⟨subd6_16_0, List.forall_mem_nil _⟩
theorem ld_okd6_17 : ldCheck G d6_17.U d6_17.ms ldd6_17 = true := by decide +kernel
theorem pre_okd6_17 : subPre G cell6 d6_17 = true := by decide +kernel
theorem subd6_17_0 : subd6_17 [] = true := by decide +kernel
theorem sbd6_17_0 : ∀ q ∈ blkd6_17_0, subd6_17 q = true := by
  unfold blkd6_17_0
  exact List.forall_mem_cons.2 ⟨subd6_17_0, List.forall_mem_nil _⟩
theorem ld_okd6_18 : ldCheck G d6_18.U d6_18.ms ldd6_18 = true := by decide +kernel
theorem pre_okd6_18 : subPre G cell6 d6_18 = true := by decide +kernel
theorem subd6_18_0 : subd6_18 [] = true := by decide +kernel
theorem sbd6_18_0 : ∀ q ∈ blkd6_18_0, subd6_18 q = true := by
  unfold blkd6_18_0
  exact List.forall_mem_cons.2 ⟨subd6_18_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C074
