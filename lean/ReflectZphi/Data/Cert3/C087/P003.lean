import ReflectZphi.Data.Cert3.C087.Base

namespace ReflectZphi.Data.Cert3.C087

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd10_0 : ldCheck G d10_0.U d10_0.ms ldd10_0 = true := by decide +kernel
theorem pre_okd10_0 : subPre G cell10 d10_0 = true := by decide +kernel
theorem subd10_0_0 : subd10_0 [-2] = true := by decide +kernel
theorem subd10_0_1 : subd10_0 [-1, -4] = true := by decide +kernel
theorem subd10_0_2 : subd10_0 [-1, -3] = true := by decide +kernel
theorem subd10_0_3 : subd10_0 [-1, -2] = true := by decide +kernel
theorem subd10_0_4 : subd10_0 [-1, -1] = true := by decide +kernel
theorem subd10_0_5 : subd10_0 [-1, 0] = true := by decide +kernel
theorem subd10_0_6 : subd10_0 [-1, 1] = true := by decide +kernel
theorem subd10_0_7 : subd10_0 [-1, 2] = true := by decide +kernel
theorem subd10_0_8 : subd10_0 [-1, 3] = true := by decide +kernel
theorem subd10_0_9 : subd10_0 [0, -4] = true := by decide +kernel
theorem subd10_0_10 : subd10_0 [0, -3] = true := by decide +kernel
theorem subd10_0_11 : subd10_0 [0, -2] = true := by decide +kernel
theorem subd10_0_12 : subd10_0 [0, -1] = true := by decide +kernel
theorem subd10_0_13 : subd10_0 [0, 0] = true := by decide +kernel
theorem subd10_0_14 : subd10_0 [0, 1] = true := by decide +kernel
theorem subd10_0_15 : subd10_0 [0, 2] = true := by decide +kernel
theorem subd10_0_16 : subd10_0 [0, 3] = true := by decide +kernel
theorem subd10_0_17 : subd10_0 [1, -4] = true := by decide +kernel
theorem subd10_0_18 : subd10_0 [1, -3] = true := by decide +kernel
theorem subd10_0_19 : subd10_0 [1, -2] = true := by decide +kernel
theorem subd10_0_20 : subd10_0 [1, -1] = true := by decide +kernel
theorem subd10_0_21 : subd10_0 [1, 0] = true := by decide +kernel
theorem subd10_0_22 : subd10_0 [1, 1] = true := by decide +kernel
theorem subd10_0_23 : subd10_0 [1, 2] = true := by decide +kernel
theorem subd10_0_24 : subd10_0 [1, 3] = true := by decide +kernel
theorem subd10_0_25 : subd10_0 [2] = true := by decide +kernel
theorem sbd10_0_0 : ∀ q ∈ blkd10_0_0, subd10_0 q = true := by
  unfold blkd10_0_0
  exact List.forall_mem_cons.2 ⟨subd10_0_0, List.forall_mem_cons.2 ⟨subd10_0_1, List.forall_mem_cons.2 ⟨subd10_0_2, List.forall_mem_cons.2 ⟨subd10_0_3, List.forall_mem_cons.2 ⟨subd10_0_4, List.forall_mem_cons.2 ⟨subd10_0_5, List.forall_mem_cons.2 ⟨subd10_0_6, List.forall_mem_cons.2 ⟨subd10_0_7, List.forall_mem_cons.2 ⟨subd10_0_8, List.forall_mem_cons.2 ⟨subd10_0_9, List.forall_mem_cons.2 ⟨subd10_0_10, List.forall_mem_cons.2 ⟨subd10_0_11, List.forall_mem_cons.2 ⟨subd10_0_12, List.forall_mem_cons.2 ⟨subd10_0_13, List.forall_mem_cons.2 ⟨subd10_0_14, List.forall_mem_cons.2 ⟨subd10_0_15, List.forall_mem_cons.2 ⟨subd10_0_16, List.forall_mem_cons.2 ⟨subd10_0_17, List.forall_mem_cons.2 ⟨subd10_0_18, List.forall_mem_cons.2 ⟨subd10_0_19, List.forall_mem_cons.2 ⟨subd10_0_20, List.forall_mem_cons.2 ⟨subd10_0_21, List.forall_mem_cons.2 ⟨subd10_0_22, List.forall_mem_cons.2 ⟨subd10_0_23, List.forall_mem_cons.2 ⟨subd10_0_24, List.forall_mem_cons.2 ⟨subd10_0_25, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd10_1 : ldCheck G d10_1.U d10_1.ms ldd10_1 = true := by decide +kernel
theorem pre_okd10_1 : subPre G cell10 d10_1 = true := by decide +kernel
theorem subd10_1_0 : subd10_1 [-2] = true := by decide +kernel
theorem subd10_1_1 : subd10_1 [-1] = true := by decide +kernel
theorem subd10_1_2 : subd10_1 [0] = true := by decide +kernel
theorem subd10_1_3 : subd10_1 [1] = true := by decide +kernel
theorem subd10_1_4 : subd10_1 [2] = true := by decide +kernel
theorem sbd10_1_0 : ∀ q ∈ blkd10_1_0, subd10_1 q = true := by
  unfold blkd10_1_0
  exact List.forall_mem_cons.2 ⟨subd10_1_0, List.forall_mem_cons.2 ⟨subd10_1_1, List.forall_mem_cons.2 ⟨subd10_1_2, List.forall_mem_cons.2 ⟨subd10_1_3, List.forall_mem_cons.2 ⟨subd10_1_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd11_0 : ldCheck G d11_0.U d11_0.ms ldd11_0 = true := by decide +kernel
theorem pre_okd11_0 : subPre G cell11 d11_0 = true := by decide +kernel
theorem subd11_0_0 : subd11_0 [-2] = true := by decide +kernel
theorem subd11_0_1 : subd11_0 [-1] = true := by decide +kernel
theorem subd11_0_2 : subd11_0 [0] = true := by decide +kernel
theorem subd11_0_3 : subd11_0 [1] = true := by decide +kernel
theorem subd11_0_4 : subd11_0 [2] = true := by decide +kernel
theorem sbd11_0_0 : ∀ q ∈ blkd11_0_0, subd11_0 q = true := by
  unfold blkd11_0_0
  exact List.forall_mem_cons.2 ⟨subd11_0_0, List.forall_mem_cons.2 ⟨subd11_0_1, List.forall_mem_cons.2 ⟨subd11_0_2, List.forall_mem_cons.2 ⟨subd11_0_3, List.forall_mem_cons.2 ⟨subd11_0_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd11_1 : ldCheck G d11_1.U d11_1.ms ldd11_1 = true := by decide +kernel
theorem pre_okd11_1 : subPre G cell11 d11_1 = true := by decide +kernel
theorem subd11_1_0 : subd11_1 [-2] = true := by decide +kernel
theorem subd11_1_1 : subd11_1 [-1] = true := by decide +kernel
theorem subd11_1_2 : subd11_1 [0] = true := by decide +kernel
theorem subd11_1_3 : subd11_1 [1] = true := by decide +kernel
theorem subd11_1_4 : subd11_1 [2] = true := by decide +kernel
theorem sbd11_1_0 : ∀ q ∈ blkd11_1_0, subd11_1 q = true := by
  unfold blkd11_1_0
  exact List.forall_mem_cons.2 ⟨subd11_1_0, List.forall_mem_cons.2 ⟨subd11_1_1, List.forall_mem_cons.2 ⟨subd11_1_2, List.forall_mem_cons.2 ⟨subd11_1_3, List.forall_mem_cons.2 ⟨subd11_1_4, List.forall_mem_nil _⟩⟩⟩⟩⟩
theorem ld_okd12_0 : ldCheck G d12_0.U d12_0.ms ldd12_0 = true := by decide +kernel
theorem pre_okd12_0 : subPre G cell12 d12_0 = true := by decide +kernel
theorem subd12_0_0 : subd12_0 [-1] = true := by decide +kernel
theorem subd12_0_1 : subd12_0 [0] = true := by decide +kernel
theorem subd12_0_2 : subd12_0 [1] = true := by decide +kernel
theorem sbd12_0_0 : ∀ q ∈ blkd12_0_0, subd12_0 q = true := by
  unfold blkd12_0_0
  exact List.forall_mem_cons.2 ⟨subd12_0_0, List.forall_mem_cons.2 ⟨subd12_0_1, List.forall_mem_cons.2 ⟨subd12_0_2, List.forall_mem_nil _⟩⟩⟩
theorem ld_okd12_1 : ldCheck G d12_1.U d12_1.ms ldd12_1 = true := by decide +kernel
theorem pre_okd12_1 : subPre G cell12 d12_1 = true := by decide +kernel
theorem subd12_1_0 : subd12_1 [] = true := by decide +kernel
theorem sbd12_1_0 : ∀ q ∈ blkd12_1_0, subd12_1 q = true := by
  unfold blkd12_1_0
  exact List.forall_mem_cons.2 ⟨subd12_1_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C087
