import ReflectZphi.Data.Cert3.C074.Base

namespace ReflectZphi.Data.Cert3.C074

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd4_4 : ldCheck G d4_4.U d4_4.ms ldd4_4 = true := by decide +kernel
theorem pre_okd4_4 : subPre G cell4 d4_4 = true := by decide +kernel
theorem subd4_4_0 : subd4_4 [] = true := by decide +kernel
theorem sbd4_4_0 : ∀ q ∈ blkd4_4_0, subd4_4 q = true := by
  unfold blkd4_4_0
  exact List.forall_mem_cons.2 ⟨subd4_4_0, List.forall_mem_nil _⟩
theorem ld_okd4_5 : ldCheck G d4_5.U d4_5.ms ldd4_5 = true := by decide +kernel
theorem pre_okd4_5 : subPre G cell4 d4_5 = true := by decide +kernel
theorem subd4_5_0 : subd4_5 [] = true := by decide +kernel
theorem sbd4_5_0 : ∀ q ∈ blkd4_5_0, subd4_5 q = true := by
  unfold blkd4_5_0
  exact List.forall_mem_cons.2 ⟨subd4_5_0, List.forall_mem_nil _⟩
theorem ld_okd4_6 : ldCheck G d4_6.U d4_6.ms ldd4_6 = true := by decide +kernel
theorem pre_okd4_6 : subPre G cell4 d4_6 = true := by decide +kernel
theorem subd4_6_0 : subd4_6 [] = true := by decide +kernel
theorem sbd4_6_0 : ∀ q ∈ blkd4_6_0, subd4_6 q = true := by
  unfold blkd4_6_0
  exact List.forall_mem_cons.2 ⟨subd4_6_0, List.forall_mem_nil _⟩
theorem ld_okd4_7 : ldCheck G d4_7.U d4_7.ms ldd4_7 = true := by decide +kernel
theorem pre_okd4_7 : subPre G cell4 d4_7 = true := by decide +kernel
theorem subd4_7_0 : subd4_7 [] = true := by decide +kernel
theorem sbd4_7_0 : ∀ q ∈ blkd4_7_0, subd4_7 q = true := by
  unfold blkd4_7_0
  exact List.forall_mem_cons.2 ⟨subd4_7_0, List.forall_mem_nil _⟩
theorem ld_okd4_8 : ldCheck G d4_8.U d4_8.ms ldd4_8 = true := by decide +kernel
theorem pre_okd4_8 : subPre G cell4 d4_8 = true := by decide +kernel
theorem subd4_8_0 : subd4_8 [] = true := by decide +kernel
theorem sbd4_8_0 : ∀ q ∈ blkd4_8_0, subd4_8 q = true := by
  unfold blkd4_8_0
  exact List.forall_mem_cons.2 ⟨subd4_8_0, List.forall_mem_nil _⟩
theorem ld_okd4_9 : ldCheck G d4_9.U d4_9.ms ldd4_9 = true := by decide +kernel
theorem pre_okd4_9 : subPre G cell4 d4_9 = true := by decide +kernel
theorem subd4_9_0 : subd4_9 [] = true := by decide +kernel
theorem sbd4_9_0 : ∀ q ∈ blkd4_9_0, subd4_9 q = true := by
  unfold blkd4_9_0
  exact List.forall_mem_cons.2 ⟨subd4_9_0, List.forall_mem_nil _⟩
theorem ld_okd4_10 : ldCheck G d4_10.U d4_10.ms ldd4_10 = true := by decide +kernel
theorem pre_okd4_10 : subPre G cell4 d4_10 = true := by decide +kernel
theorem subd4_10_0 : subd4_10 [] = true := by decide +kernel
theorem sbd4_10_0 : ∀ q ∈ blkd4_10_0, subd4_10 q = true := by
  unfold blkd4_10_0
  exact List.forall_mem_cons.2 ⟨subd4_10_0, List.forall_mem_nil _⟩
theorem ld_okd4_11 : ldCheck G d4_11.U d4_11.ms ldd4_11 = true := by decide +kernel
theorem pre_okd4_11 : subPre G cell4 d4_11 = true := by decide +kernel
theorem subd4_11_0 : subd4_11 [] = true := by decide +kernel
theorem sbd4_11_0 : ∀ q ∈ blkd4_11_0, subd4_11 q = true := by
  unfold blkd4_11_0
  exact List.forall_mem_cons.2 ⟨subd4_11_0, List.forall_mem_nil _⟩
theorem ld_okd4_12 : ldCheck G d4_12.U d4_12.ms ldd4_12 = true := by decide +kernel
theorem pre_okd4_12 : subPre G cell4 d4_12 = true := by decide +kernel
theorem subd4_12_0 : subd4_12 [] = true := by decide +kernel
theorem sbd4_12_0 : ∀ q ∈ blkd4_12_0, subd4_12 q = true := by
  unfold blkd4_12_0
  exact List.forall_mem_cons.2 ⟨subd4_12_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C074
