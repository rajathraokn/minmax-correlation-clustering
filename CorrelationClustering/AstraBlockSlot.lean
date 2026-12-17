import CorrelationClustering.AstraReload

namespace CorrelationClustering.Astra.Exec
open Bits
variable {α : Type*} {n : ℕ}

def lookupLoop (w : ℕ) (fallback : α) : ℕ → List α → α × ℕ
  | _, [] => (fallback,1)
  | j, x::xs =>
    if emptyFuel w j then (x,w+2) else
    let a := lookupLoop w fallback (subBits w j 1 0) xs
    (a.1,a.2+(2*w+3))

theorem lookupLoop_spec (w : ℕ) (fallback : α) (j : ℕ) (xs : List α) (fit : j < 2^w) :
    (lookupLoop w fallback j xs).1 = xs[j]?.getD fallback ∧
    (lookupLoop w fallback j xs).2 ≤ (j+1)*(2*w+3) := by
  induction xs generalizing j with
  | nil => simp [lookupLoop]; nlinarith
  | cons x xs ih =>
    cases j with
    | zero =>
      simp [lookupLoop,emptyFuel_spec fit]
      omega
    | succ j =>
      obtain ⟨eq,le⟩ := ih j (by omega)
      have sub := subBits_spec w (j+1) 1 0 fit (by decide) (by omega)
      simp only [lookupLoop,emptyFuel_spec fit,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,
        if_false,sub,add_zero,Nat.add_sub_cancel,eq,List.getElem?_cons_succ]
      rw [Nat.succ_mul (j+1)]
      exact ⟨trivial,Nat.add_le_add_right le _⟩

def slot (db : List (Read.Block n)) (B : ℕ) :=
  let z := lookupLoop B.size ([],[]) B db
  (z.1,z.2+B.size)

def slotFee (n : ℕ) := (n+1)*(2*n+3)+n

theorem slot_spec (G : SignedGraph (Fin n)) (r B : ℕ) (hb : B ≤ n) :
    let a := slot (reload G r).1 B
    a.1 = budgetSource G r B ∧ a.2 ≤ slotFee n := by
  obtain ⟨eq,le⟩ := lookupLoop_spec B.size ([],[]) B (sources G r) (Nat.size_le.mp le_rfl)
  have size := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hb
  have item : (sources G r)[B]? = some (budgetSource G r B) := by
    simp [sources,budgetSource,List.getElem?_range,show B < n+1 by omega]
  simp only [slot,(reload_spec G r).1,eq,item,Option.getD_some]
  exact ⟨trivial,Nat.add_le_add (le.trans (by gcongr)) size⟩

#print axioms lookupLoop_spec
#print axioms slot_spec
end CorrelationClustering.Astra.Exec
