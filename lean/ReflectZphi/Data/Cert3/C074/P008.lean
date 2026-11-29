import ReflectZphi.Data.Cert3.C074.Base

namespace ReflectZphi.Data.Cert3.C074

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd3_14 : ldCheck G d3_14.U d3_14.ms ldd3_14 = true := by decide +kernel
theorem pre_okd3_14 : subPre G cell3 d3_14 = true := by decide +kernel
theorem subd3_14_0 : subd3_14 [] = true := by decide +kernel
theorem sbd3_14_0 : ∀ q ∈ blkd3_14_0, subd3_14 q = true := by
  unfold blkd3_14_0
  exact List.forall_mem_cons.2 ⟨subd3_14_0, List.forall_mem_nil _⟩
theorem ld_okd3_15 : ldCheck G d3_15.U d3_15.ms ldd3_15 = true := by decide +kernel
theorem pre_okd3_15 : subPre G cell3 d3_15 = true := by decide +kernel
theorem subd3_15_0 : subd3_15 [] = true := by decide +kernel
theorem sbd3_15_0 : ∀ q ∈ blkd3_15_0, subd3_15 q = true := by
  unfold blkd3_15_0
  exact List.forall_mem_cons.2 ⟨subd3_15_0, List.forall_mem_nil _⟩
theorem ld_okd3_16 : ldCheck G d3_16.U d3_16.ms ldd3_16 = true := by decide +kernel
theorem pre_okd3_16 : subPre G cell3 d3_16 = true := by decide +kernel
theorem subd3_16_0 : subd3_16 [] = true := by decide +kernel
theorem sbd3_16_0 : ∀ q ∈ blkd3_16_0, subd3_16 q = true := by
  unfold blkd3_16_0
  exact List.forall_mem_cons.2 ⟨subd3_16_0, List.forall_mem_nil _⟩
theorem ld_okd3_17 : ldCheck G d3_17.U d3_17.ms ldd3_17 = true := by decide +kernel
theorem pre_okd3_17 : subPre G cell3 d3_17 = true := by decide +kernel
theorem subd3_17_0 : subd3_17 [] = true := by decide +kernel
theorem sbd3_17_0 : ∀ q ∈ blkd3_17_0, subd3_17 q = true := by
  unfold blkd3_17_0
  exact List.forall_mem_cons.2 ⟨subd3_17_0, List.forall_mem_nil _⟩
theorem ld_okd3_18 : ldCheck G d3_18.U d3_18.ms ldd3_18 = true := by decide +kernel
theorem pre_okd3_18 : subPre G cell3 d3_18 = true := by decide +kernel
theorem subd3_18_0 : subd3_18 [] = true := by decide +kernel
theorem sbd3_18_0 : ∀ q ∈ blkd3_18_0, subd3_18 q = true := by
  unfold blkd3_18_0
  exact List.forall_mem_cons.2 ⟨subd3_18_0, List.forall_mem_nil _⟩
theorem ld_okd4_0 : ldCheck G d4_0.U d4_0.ms ldd4_0 = true := by decide +kernel
theorem pre_okd4_0 : subPre G cell4 d4_0 = true := by decide +kernel
theorem subd4_0_0 : subd4_0 [] = true := by decide +kernel
theorem sbd4_0_0 : ∀ q ∈ blkd4_0_0, subd4_0 q = true := by
  unfold blkd4_0_0
  exact List.forall_mem_cons.2 ⟨subd4_0_0, List.forall_mem_nil _⟩
theorem ld_okd4_1 : ldCheck G d4_1.U d4_1.ms ldd4_1 = true := by decide +kernel
theorem pre_okd4_1 : subPre G cell4 d4_1 = true := by decide +kernel
theorem subd4_1_0 : subd4_1 [] = true := by decide +kernel
theorem sbd4_1_0 : ∀ q ∈ blkd4_1_0, subd4_1 q = true := by
  unfold blkd4_1_0
  exact List.forall_mem_cons.2 ⟨subd4_1_0, List.forall_mem_nil _⟩
theorem ld_okd4_2 : ldCheck G d4_2.U d4_2.ms ldd4_2 = true := by decide +kernel
theorem pre_okd4_2 : subPre G cell4 d4_2 = true := by decide +kernel
theorem subd4_2_0 : subd4_2 [] = true := by decide +kernel
theorem sbd4_2_0 : ∀ q ∈ blkd4_2_0, subd4_2 q = true := by
  unfold blkd4_2_0
  exact List.forall_mem_cons.2 ⟨subd4_2_0, List.forall_mem_nil _⟩
theorem ld_okd4_3 : ldCheck G d4_3.U d4_3.ms ldd4_3 = true := by decide +kernel
theorem pre_okd4_3 : subPre G cell4 d4_3 = true := by decide +kernel
theorem subd4_3_0 : subd4_3 [] = true := by decide +kernel
theorem sbd4_3_0 : ∀ q ∈ blkd4_3_0, subd4_3 q = true := by
  unfold blkd4_3_0
  exact List.forall_mem_cons.2 ⟨subd4_3_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C074
