import ReflectZphi.Data.Cert3.C075.Base

namespace ReflectZphi.Data.Cert3.C075

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd7_7 : ldCheck G d7_7.U d7_7.ms ldd7_7 = true := by decide +kernel
theorem pre_okd7_7 : subPre G cell7 d7_7 = true := by decide +kernel
theorem subd7_7_0 : subd7_7 [] = true := by decide +kernel
theorem sbd7_7_0 : ∀ q ∈ blkd7_7_0, subd7_7 q = true := by
  unfold blkd7_7_0
  exact List.forall_mem_cons.2 ⟨subd7_7_0, List.forall_mem_nil _⟩
theorem ld_okd7_8 : ldCheck G d7_8.U d7_8.ms ldd7_8 = true := by decide +kernel
theorem pre_okd7_8 : subPre G cell7 d7_8 = true := by decide +kernel
theorem subd7_8_0 : subd7_8 [] = true := by decide +kernel
theorem sbd7_8_0 : ∀ q ∈ blkd7_8_0, subd7_8 q = true := by
  unfold blkd7_8_0
  exact List.forall_mem_cons.2 ⟨subd7_8_0, List.forall_mem_nil _⟩
theorem ld_okd7_9 : ldCheck G d7_9.U d7_9.ms ldd7_9 = true := by decide +kernel
theorem pre_okd7_9 : subPre G cell7 d7_9 = true := by decide +kernel
theorem subd7_9_0 : subd7_9 [] = true := by decide +kernel
theorem sbd7_9_0 : ∀ q ∈ blkd7_9_0, subd7_9 q = true := by
  unfold blkd7_9_0
  exact List.forall_mem_cons.2 ⟨subd7_9_0, List.forall_mem_nil _⟩
theorem ld_okd7_10 : ldCheck G d7_10.U d7_10.ms ldd7_10 = true := by decide +kernel
theorem pre_okd7_10 : subPre G cell7 d7_10 = true := by decide +kernel
theorem subd7_10_0 : subd7_10 [] = true := by decide +kernel
theorem sbd7_10_0 : ∀ q ∈ blkd7_10_0, subd7_10 q = true := by
  unfold blkd7_10_0
  exact List.forall_mem_cons.2 ⟨subd7_10_0, List.forall_mem_nil _⟩
theorem ld_okd7_11 : ldCheck G d7_11.U d7_11.ms ldd7_11 = true := by decide +kernel
theorem pre_okd7_11 : subPre G cell7 d7_11 = true := by decide +kernel
theorem subd7_11_0 : subd7_11 [] = true := by decide +kernel
theorem sbd7_11_0 : ∀ q ∈ blkd7_11_0, subd7_11 q = true := by
  unfold blkd7_11_0
  exact List.forall_mem_cons.2 ⟨subd7_11_0, List.forall_mem_nil _⟩
theorem ld_okd7_12 : ldCheck G d7_12.U d7_12.ms ldd7_12 = true := by decide +kernel
theorem pre_okd7_12 : subPre G cell7 d7_12 = true := by decide +kernel
theorem subd7_12_0 : subd7_12 [] = true := by decide +kernel
theorem sbd7_12_0 : ∀ q ∈ blkd7_12_0, subd7_12 q = true := by
  unfold blkd7_12_0
  exact List.forall_mem_cons.2 ⟨subd7_12_0, List.forall_mem_nil _⟩
theorem ld_okd7_13 : ldCheck G d7_13.U d7_13.ms ldd7_13 = true := by decide +kernel
theorem pre_okd7_13 : subPre G cell7 d7_13 = true := by decide +kernel
theorem subd7_13_0 : subd7_13 [] = true := by decide +kernel
theorem sbd7_13_0 : ∀ q ∈ blkd7_13_0, subd7_13 q = true := by
  unfold blkd7_13_0
  exact List.forall_mem_cons.2 ⟨subd7_13_0, List.forall_mem_nil _⟩
theorem ld_okd8_0 : ldCheck G d8_0.U d8_0.ms ldd8_0 = true := by decide +kernel
theorem pre_okd8_0 : subPre G cell8 d8_0 = true := by decide +kernel
theorem subd8_0_0 : subd8_0 [] = true := by decide +kernel
theorem sbd8_0_0 : ∀ q ∈ blkd8_0_0, subd8_0 q = true := by
  unfold blkd8_0_0
  exact List.forall_mem_cons.2 ⟨subd8_0_0, List.forall_mem_nil _⟩
theorem ld_okd8_1 : ldCheck G d8_1.U d8_1.ms ldd8_1 = true := by decide +kernel
theorem pre_okd8_1 : subPre G cell8 d8_1 = true := by decide +kernel
theorem subd8_1_0 : subd8_1 [] = true := by decide +kernel
theorem sbd8_1_0 : ∀ q ∈ blkd8_1_0, subd8_1 q = true := by
  unfold blkd8_1_0
  exact List.forall_mem_cons.2 ⟨subd8_1_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C075
