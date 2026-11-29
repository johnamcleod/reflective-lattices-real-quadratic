import Mathlib

/-!
# Reassembling chunk lists without indexing

`windowNorms_of_chunks` yields `(List.range k).flatMap cs ++ rest`; with `cs i = L.getD i []`
a kernel evaluation of that list is quadratic in `k` (each `getD` walks `L`), which needed
more than 4 GB for `k = 1129` (class 74 over ℤ[√3]). `flatMap_range_getD` replaces it by
`L.flatten`, which the kernel evaluates in linear time.
-/

namespace ReflectZphi.RootNorms

theorem flatMap_range_getD {α : Type*} (L : List (List α)) (k : ℕ) (hk : L.length = k) :
    (List.range k).flatMap (fun i => L.getD i []) = L.flatten := by
  subst hk
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatten_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]

end ReflectZphi.RootNorms
