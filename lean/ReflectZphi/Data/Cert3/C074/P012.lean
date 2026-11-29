import ReflectZphi.Data.Cert3.C074.Base

namespace ReflectZphi.Data.Cert3.C074

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd5_12 : ldCheck G d5_12.U d5_12.ms ldd5_12 = true := by decide +kernel
theorem pre_okd5_12 : subPre G cell5 d5_12 = true := by decide +kernel
theorem subd5_12_0 : subd5_12 [] = true := by decide +kernel
theorem sbd5_12_0 : ∀ q ∈ blkd5_12_0, subd5_12 q = true := by
  unfold blkd5_12_0
  exact List.forall_mem_cons.2 ⟨subd5_12_0, List.forall_mem_nil _⟩
theorem ld_okd5_13 : ldCheck G d5_13.U d5_13.ms ldd5_13 = true := by decide +kernel
theorem pre_okd5_13 : subPre G cell5 d5_13 = true := by decide +kernel
theorem subd5_13_0 : subd5_13 [] = true := by decide +kernel
theorem sbd5_13_0 : ∀ q ∈ blkd5_13_0, subd5_13 q = true := by
  unfold blkd5_13_0
  exact List.forall_mem_cons.2 ⟨subd5_13_0, List.forall_mem_nil _⟩
theorem ld_okd5_14 : ldCheck G d5_14.U d5_14.ms ldd5_14 = true := by decide +kernel
theorem pre_okd5_14 : subPre G cell5 d5_14 = true := by decide +kernel
theorem subd5_14_0 : subd5_14 [] = true := by decide +kernel
theorem sbd5_14_0 : ∀ q ∈ blkd5_14_0, subd5_14 q = true := by
  unfold blkd5_14_0
  exact List.forall_mem_cons.2 ⟨subd5_14_0, List.forall_mem_nil _⟩
theorem ld_okd5_15 : ldCheck G d5_15.U d5_15.ms ldd5_15 = true := by decide +kernel
theorem pre_okd5_15 : subPre G cell5 d5_15 = true := by decide +kernel
theorem subd5_15_0 : subd5_15 [] = true := by decide +kernel
theorem sbd5_15_0 : ∀ q ∈ blkd5_15_0, subd5_15 q = true := by
  unfold blkd5_15_0
  exact List.forall_mem_cons.2 ⟨subd5_15_0, List.forall_mem_nil _⟩
theorem ld_okd5_16 : ldCheck G d5_16.U d5_16.ms ldd5_16 = true := by decide +kernel
theorem pre_okd5_16 : subPre G cell5 d5_16 = true := by decide +kernel
theorem subd5_16_0 : subd5_16 [] = true := by decide +kernel
theorem sbd5_16_0 : ∀ q ∈ blkd5_16_0, subd5_16 q = true := by
  unfold blkd5_16_0
  exact List.forall_mem_cons.2 ⟨subd5_16_0, List.forall_mem_nil _⟩
theorem ld_okd5_17 : ldCheck G d5_17.U d5_17.ms ldd5_17 = true := by decide +kernel
theorem pre_okd5_17 : subPre G cell5 d5_17 = true := by decide +kernel
theorem subd5_17_0 : subd5_17 [] = true := by decide +kernel
theorem sbd5_17_0 : ∀ q ∈ blkd5_17_0, subd5_17 q = true := by
  unfold blkd5_17_0
  exact List.forall_mem_cons.2 ⟨subd5_17_0, List.forall_mem_nil _⟩
theorem ld_okd5_18 : ldCheck G d5_18.U d5_18.ms ldd5_18 = true := by decide +kernel
theorem pre_okd5_18 : subPre G cell5 d5_18 = true := by decide +kernel
theorem subd5_18_0 : subd5_18 [] = true := by decide +kernel
theorem sbd5_18_0 : ∀ q ∈ blkd5_18_0, subd5_18 q = true := by
  unfold blkd5_18_0
  exact List.forall_mem_cons.2 ⟨subd5_18_0, List.forall_mem_nil _⟩
theorem ld_okd6_0 : ldCheck G d6_0.U d6_0.ms ldd6_0 = true := by decide +kernel
theorem pre_okd6_0 : subPre G cell6 d6_0 = true := by decide +kernel
theorem subd6_0_0 : subd6_0 [] = true := by decide +kernel
theorem sbd6_0_0 : ∀ q ∈ blkd6_0_0, subd6_0 q = true := by
  unfold blkd6_0_0
  exact List.forall_mem_cons.2 ⟨subd6_0_0, List.forall_mem_nil _⟩
theorem ld_okd6_1 : ldCheck G d6_1.U d6_1.ms ldd6_1 = true := by decide +kernel
theorem pre_okd6_1 : subPre G cell6 d6_1 = true := by decide +kernel
theorem subd6_1_0 : subd6_1 [] = true := by decide +kernel
theorem sbd6_1_0 : ∀ q ∈ blkd6_1_0, subd6_1 q = true := by
  unfold blkd6_1_0
  exact List.forall_mem_cons.2 ⟨subd6_1_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C074
