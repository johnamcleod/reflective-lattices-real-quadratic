import ReflectZphi.Data.Cert3.C074.Base

namespace ReflectZphi.Data.Cert3.C074

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd3_5 : ldCheck G d3_5.U d3_5.ms ldd3_5 = true := by decide +kernel
theorem pre_okd3_5 : subPre G cell3 d3_5 = true := by decide +kernel
theorem subd3_5_0 : subd3_5 [] = true := by decide +kernel
theorem sbd3_5_0 : ∀ q ∈ blkd3_5_0, subd3_5 q = true := by
  unfold blkd3_5_0
  exact List.forall_mem_cons.2 ⟨subd3_5_0, List.forall_mem_nil _⟩
theorem ld_okd3_6 : ldCheck G d3_6.U d3_6.ms ldd3_6 = true := by decide +kernel
theorem pre_okd3_6 : subPre G cell3 d3_6 = true := by decide +kernel
theorem subd3_6_0 : subd3_6 [] = true := by decide +kernel
theorem sbd3_6_0 : ∀ q ∈ blkd3_6_0, subd3_6 q = true := by
  unfold blkd3_6_0
  exact List.forall_mem_cons.2 ⟨subd3_6_0, List.forall_mem_nil _⟩
theorem ld_okd3_7 : ldCheck G d3_7.U d3_7.ms ldd3_7 = true := by decide +kernel
theorem pre_okd3_7 : subPre G cell3 d3_7 = true := by decide +kernel
theorem subd3_7_0 : subd3_7 [] = true := by decide +kernel
theorem sbd3_7_0 : ∀ q ∈ blkd3_7_0, subd3_7 q = true := by
  unfold blkd3_7_0
  exact List.forall_mem_cons.2 ⟨subd3_7_0, List.forall_mem_nil _⟩
theorem ld_okd3_8 : ldCheck G d3_8.U d3_8.ms ldd3_8 = true := by decide +kernel
theorem pre_okd3_8 : subPre G cell3 d3_8 = true := by decide +kernel
theorem subd3_8_0 : subd3_8 [] = true := by decide +kernel
theorem sbd3_8_0 : ∀ q ∈ blkd3_8_0, subd3_8 q = true := by
  unfold blkd3_8_0
  exact List.forall_mem_cons.2 ⟨subd3_8_0, List.forall_mem_nil _⟩
theorem ld_okd3_9 : ldCheck G d3_9.U d3_9.ms ldd3_9 = true := by decide +kernel
theorem pre_okd3_9 : subPre G cell3 d3_9 = true := by decide +kernel
theorem subd3_9_0 : subd3_9 [] = true := by decide +kernel
theorem sbd3_9_0 : ∀ q ∈ blkd3_9_0, subd3_9 q = true := by
  unfold blkd3_9_0
  exact List.forall_mem_cons.2 ⟨subd3_9_0, List.forall_mem_nil _⟩
theorem ld_okd3_10 : ldCheck G d3_10.U d3_10.ms ldd3_10 = true := by decide +kernel
theorem pre_okd3_10 : subPre G cell3 d3_10 = true := by decide +kernel
theorem subd3_10_0 : subd3_10 [] = true := by decide +kernel
theorem sbd3_10_0 : ∀ q ∈ blkd3_10_0, subd3_10 q = true := by
  unfold blkd3_10_0
  exact List.forall_mem_cons.2 ⟨subd3_10_0, List.forall_mem_nil _⟩
theorem ld_okd3_11 : ldCheck G d3_11.U d3_11.ms ldd3_11 = true := by decide +kernel
theorem pre_okd3_11 : subPre G cell3 d3_11 = true := by decide +kernel
theorem subd3_11_0 : subd3_11 [] = true := by decide +kernel
theorem sbd3_11_0 : ∀ q ∈ blkd3_11_0, subd3_11 q = true := by
  unfold blkd3_11_0
  exact List.forall_mem_cons.2 ⟨subd3_11_0, List.forall_mem_nil _⟩
theorem ld_okd3_12 : ldCheck G d3_12.U d3_12.ms ldd3_12 = true := by decide +kernel
theorem pre_okd3_12 : subPre G cell3 d3_12 = true := by decide +kernel
theorem subd3_12_0 : subd3_12 [] = true := by decide +kernel
theorem sbd3_12_0 : ∀ q ∈ blkd3_12_0, subd3_12 q = true := by
  unfold blkd3_12_0
  exact List.forall_mem_cons.2 ⟨subd3_12_0, List.forall_mem_nil _⟩
theorem ld_okd3_13 : ldCheck G d3_13.U d3_13.ms ldd3_13 = true := by decide +kernel
theorem pre_okd3_13 : subPre G cell3 d3_13 = true := by decide +kernel
theorem subd3_13_0 : subd3_13 [] = true := by decide +kernel
theorem sbd3_13_0 : ∀ q ∈ blkd3_13_0, subd3_13 q = true := by
  unfold blkd3_13_0
  exact List.forall_mem_cons.2 ⟨subd3_13_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C074
