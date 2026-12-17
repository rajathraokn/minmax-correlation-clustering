import CorrelationClustering.AstraBoxRootPlan

namespace CorrelationClustering.Astra.UnitBox

abbrev SparseRow := List (ℤ × ℕ) × ℤ

def sparseEntry (x : SparseRow) (j : ℕ) : ℤ :=
  (x.1.map fun t => if j = t.2 then t.1 else 0).sum

def sparseKeys (n : ℕ) (xs : List SparseRow) : List (KeyRow n) :=
  xs.map fun x => (@List.idxOf _ instBEqOfDecidableEq x xs,
    (fun j => sparseEntry x j.val),x.2)

structure SparseTrial where
  key : KeyInput
  rows : List SparseRow
  exactKeys : sparseKeys key.plan.base.cols rows = key.data

def SparseLimit (t : SparseTrial) (S : ℕ) :=
  t.key.plan.base.cols ≤ S ∧ t.rows.length ≤ S ∧ ∀ x ∈ t.rows,
    x.1.length ≤ S ∧ x.2.natAbs ≤ S ∧ ∀ p ∈ x.1, p.1.natAbs ≤ S ∧ p.2 ≤ S

theorem sparse_first {α : Type} [DecidableEq α] (xs : List α) (x : α) (hx : x ∈ xs) :
    (List.range xs.length).find? (fun i => decide (xs[i]? = some x)) = some (xs.idxOf x) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.find?_cons,List.find?_map]
    by_cases h : a = x
    · subst a
      simp
    · have h' := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))
      simp only [Function.comp_def,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Option.some.injEq,h,decide_false,h',Option.map_some]
      simp [h]

#print axioms sparse_first
end CorrelationClustering.Astra.UnitBox
