import ReflectZphi.Data.Cert3.C074.Base

namespace ReflectZphi.Data.Cert3.C074

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd0_9 : ldCheck G d0_9.U d0_9.ms ldd0_9 = true := by decide +kernel
theorem pre_okd0_9 : subPre G cell0 d0_9 = true := by decide +kernel
theorem subd0_9_0 : subd0_9 [] = true := by decide +kernel
theorem sbd0_9_0 : ∀ q ∈ blkd0_9_0, subd0_9 q = true := by
  unfold blkd0_9_0
  exact List.forall_mem_cons.2 ⟨subd0_9_0, List.forall_mem_nil _⟩
theorem ld_okd0_10 : ldCheck G d0_10.U d0_10.ms ldd0_10 = true := by decide +kernel
theorem pre_okd0_10 : subPre G cell0 d0_10 = true := by decide +kernel
theorem subd0_10_0 : subd0_10 [] = true := by decide +kernel
theorem sbd0_10_0 : ∀ q ∈ blkd0_10_0, subd0_10 q = true := by
  unfold blkd0_10_0
  exact List.forall_mem_cons.2 ⟨subd0_10_0, List.forall_mem_nil _⟩
theorem ld_okd0_11 : ldCheck G d0_11.U d0_11.ms ldd0_11 = true := by decide +kernel
theorem pre_okd0_11 : subPre G cell0 d0_11 = true := by decide +kernel
theorem subd0_11_0 : subd0_11 [] = true := by decide +kernel
theorem sbd0_11_0 : ∀ q ∈ blkd0_11_0, subd0_11 q = true := by
  unfold blkd0_11_0
  exact List.forall_mem_cons.2 ⟨subd0_11_0, List.forall_mem_nil _⟩
theorem ld_okd0_12 : ldCheck G d0_12.U d0_12.ms ldd0_12 = true := by decide +kernel
theorem pre_okd0_12 : subPre G cell0 d0_12 = true := by decide +kernel
theorem subd0_12_0 : subd0_12 [] = true := by decide +kernel
theorem sbd0_12_0 : ∀ q ∈ blkd0_12_0, subd0_12 q = true := by
  unfold blkd0_12_0
  exact List.forall_mem_cons.2 ⟨subd0_12_0, List.forall_mem_nil _⟩
theorem ld_okd0_13 : ldCheck G d0_13.U d0_13.ms ldd0_13 = true := by decide +kernel
theorem pre_okd0_13 : subPre G cell0 d0_13 = true := by decide +kernel
theorem subd0_13_0 : subd0_13 [] = true := by decide +kernel
theorem sbd0_13_0 : ∀ q ∈ blkd0_13_0, subd0_13 q = true := by
  unfold blkd0_13_0
  exact List.forall_mem_cons.2 ⟨subd0_13_0, List.forall_mem_nil _⟩
theorem ld_okd0_14 : ldCheck G d0_14.U d0_14.ms ldd0_14 = true := by decide +kernel
theorem pre_okd0_14 : subPre G cell0 d0_14 = true := by decide +kernel
theorem subd0_14_0 : subd0_14 [] = true := by decide +kernel
theorem sbd0_14_0 : ∀ q ∈ blkd0_14_0, subd0_14 q = true := by
  unfold blkd0_14_0
  exact List.forall_mem_cons.2 ⟨subd0_14_0, List.forall_mem_nil _⟩
theorem ld_okd0_15 : ldCheck G d0_15.U d0_15.ms ldd0_15 = true := by decide +kernel
theorem pre_okd0_15 : subPre G cell0 d0_15 = true := by decide +kernel
theorem subd0_15_0 : subd0_15 [] = true := by decide +kernel
theorem sbd0_15_0 : ∀ q ∈ blkd0_15_0, subd0_15 q = true := by
  unfold blkd0_15_0
  exact List.forall_mem_cons.2 ⟨subd0_15_0, List.forall_mem_nil _⟩
theorem ld_okd0_16 : ldCheck G d0_16.U d0_16.ms ldd0_16 = true := by decide +kernel
theorem pre_okd0_16 : subPre G cell0 d0_16 = true := by decide +kernel
theorem subd0_16_0 : subd0_16 [] = true := by decide +kernel
theorem sbd0_16_0 : ∀ q ∈ blkd0_16_0, subd0_16 q = true := by
  unfold blkd0_16_0
  exact List.forall_mem_cons.2 ⟨subd0_16_0, List.forall_mem_nil _⟩
theorem ld_okd0_17 : ldCheck G d0_17.U d0_17.ms ldd0_17 = true := by decide +kernel
theorem pre_okd0_17 : subPre G cell0 d0_17 = true := by decide +kernel
theorem subd0_17_0 : subd0_17 [] = true := by decide +kernel
theorem sbd0_17_0 : ∀ q ∈ blkd0_17_0, subd0_17 q = true := by
  unfold blkd0_17_0
  exact List.forall_mem_cons.2 ⟨subd0_17_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C074
