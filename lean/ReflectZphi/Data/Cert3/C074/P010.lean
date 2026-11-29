import ReflectZphi.Data.Cert3.C074.Base

namespace ReflectZphi.Data.Cert3.C074

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd4_13 : ldCheck G d4_13.U d4_13.ms ldd4_13 = true := by decide +kernel
theorem pre_okd4_13 : subPre G cell4 d4_13 = true := by decide +kernel
theorem subd4_13_0 : subd4_13 [] = true := by decide +kernel
theorem sbd4_13_0 : ∀ q ∈ blkd4_13_0, subd4_13 q = true := by
  unfold blkd4_13_0
  exact List.forall_mem_cons.2 ⟨subd4_13_0, List.forall_mem_nil _⟩
theorem ld_okd4_14 : ldCheck G d4_14.U d4_14.ms ldd4_14 = true := by decide +kernel
theorem pre_okd4_14 : subPre G cell4 d4_14 = true := by decide +kernel
theorem subd4_14_0 : subd4_14 [] = true := by decide +kernel
theorem sbd4_14_0 : ∀ q ∈ blkd4_14_0, subd4_14 q = true := by
  unfold blkd4_14_0
  exact List.forall_mem_cons.2 ⟨subd4_14_0, List.forall_mem_nil _⟩
theorem ld_okd4_15 : ldCheck G d4_15.U d4_15.ms ldd4_15 = true := by decide +kernel
theorem pre_okd4_15 : subPre G cell4 d4_15 = true := by decide +kernel
theorem subd4_15_0 : subd4_15 [] = true := by decide +kernel
theorem sbd4_15_0 : ∀ q ∈ blkd4_15_0, subd4_15 q = true := by
  unfold blkd4_15_0
  exact List.forall_mem_cons.2 ⟨subd4_15_0, List.forall_mem_nil _⟩
theorem ld_okd4_16 : ldCheck G d4_16.U d4_16.ms ldd4_16 = true := by decide +kernel
theorem pre_okd4_16 : subPre G cell4 d4_16 = true := by decide +kernel
theorem subd4_16_0 : subd4_16 [] = true := by decide +kernel
theorem sbd4_16_0 : ∀ q ∈ blkd4_16_0, subd4_16 q = true := by
  unfold blkd4_16_0
  exact List.forall_mem_cons.2 ⟨subd4_16_0, List.forall_mem_nil _⟩
theorem ld_okd4_17 : ldCheck G d4_17.U d4_17.ms ldd4_17 = true := by decide +kernel
theorem pre_okd4_17 : subPre G cell4 d4_17 = true := by decide +kernel
theorem subd4_17_0 : subd4_17 [] = true := by decide +kernel
theorem sbd4_17_0 : ∀ q ∈ blkd4_17_0, subd4_17 q = true := by
  unfold blkd4_17_0
  exact List.forall_mem_cons.2 ⟨subd4_17_0, List.forall_mem_nil _⟩
theorem ld_okd4_18 : ldCheck G d4_18.U d4_18.ms ldd4_18 = true := by decide +kernel
theorem pre_okd4_18 : subPre G cell4 d4_18 = true := by decide +kernel
theorem subd4_18_0 : subd4_18 [] = true := by decide +kernel
theorem sbd4_18_0 : ∀ q ∈ blkd4_18_0, subd4_18 q = true := by
  unfold blkd4_18_0
  exact List.forall_mem_cons.2 ⟨subd4_18_0, List.forall_mem_nil _⟩
theorem ld_okd5_0 : ldCheck G d5_0.U d5_0.ms ldd5_0 = true := by decide +kernel
theorem pre_okd5_0 : subPre G cell5 d5_0 = true := by decide +kernel
theorem subd5_0_0 : subd5_0 [] = true := by decide +kernel
theorem sbd5_0_0 : ∀ q ∈ blkd5_0_0, subd5_0 q = true := by
  unfold blkd5_0_0
  exact List.forall_mem_cons.2 ⟨subd5_0_0, List.forall_mem_nil _⟩
theorem ld_okd5_1 : ldCheck G d5_1.U d5_1.ms ldd5_1 = true := by decide +kernel
theorem pre_okd5_1 : subPre G cell5 d5_1 = true := by decide +kernel
theorem subd5_1_0 : subd5_1 [] = true := by decide +kernel
theorem sbd5_1_0 : ∀ q ∈ blkd5_1_0, subd5_1 q = true := by
  unfold blkd5_1_0
  exact List.forall_mem_cons.2 ⟨subd5_1_0, List.forall_mem_nil _⟩
theorem ld_okd5_2 : ldCheck G d5_2.U d5_2.ms ldd5_2 = true := by decide +kernel
theorem pre_okd5_2 : subPre G cell5 d5_2 = true := by decide +kernel
theorem subd5_2_0 : subd5_2 [] = true := by decide +kernel
theorem sbd5_2_0 : ∀ q ∈ blkd5_2_0, subd5_2 q = true := by
  unfold blkd5_2_0
  exact List.forall_mem_cons.2 ⟨subd5_2_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C074
