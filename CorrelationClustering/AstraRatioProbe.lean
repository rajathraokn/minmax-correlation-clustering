import CorrelationClustering.AstraScoreRatio

namespace CorrelationClustering.Astra.Exec.Bits.Ratio

def scan {α : Type*} (p : α → Bool × ℕ) : List α → (Option α × ℕ) × ℕ
  | [] => ((none,0),0)
  | x::xs =>
    let z := p x
    if z.1 then ((some x,1),z.2) else
    let t := scan p xs
    ((t.1.1,t.1.2+1),z.2+t.2)

theorem scan_spec {α : Type*} (p : α → Bool × ℕ) (f : α → Bool) (C : ℕ)
    (same : ∀ x, (p x).1 = f x) (le : ∀ x, (p x).2 ≤ C) (xs : List α) :
    (scan p xs).1 = probe f xs ∧ (scan p xs).2 ≤ xs.length*C := by
  induction xs with
  | nil => simp [scan,probe]
  | cons x xs ih =>
    simp only [scan,probe,same,ih.1,List.length_cons,Nat.succ_mul,add_comm (_ * C) C]
    cases f x
    · exact ⟨rfl,Nat.add_le_add (le x) ih.2⟩
    · exact ⟨rfl,(le x).trans (Nat.le_add_right _ _)⟩

variable {V : Type*} [DecidableEq V] {xs : List V}

def order (xs : List V) (bad outer : V → Finset V) :
    ℕ → List V → Finset V → (List V × ℕ) × ℕ
  | 0, rest, _ => ((rest,0),0)
  | k+1, rest, T =>
    let a := scan (center xs bad outer T) rest
    let used := a.1.2*T.card
    match a.1.1 with
    | none => ((rest,used),a.2)
    | some c =>
      let z := order xs bad outer k (rest.erase c) (T.filter fun x => c ∉ outer x)
      ((c::z.1.1,used+z.1.2),a.2+z.2)

theorem order_spec (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (bad outer : V → Finset V)
    (k : ℕ) (rest : List V) (T : Finset V) {H : ℕ} (big : 16 ≤ H) (size : xs.length ≤ H) :
    let a := order xs bad outer k rest T
    a.1 = centers bad outer k rest T ∧ a.2 ≤ k*(rest.length*H^27) := by
  induction k generalizing rest T with
  | zero => simp [order,centers]
  | succ k ih =>
    let f := fun c => decide (∑ x ∈ T, revealDelta (bad x) (outer x) c ≤ 0)
    obtain ⟨eq,le⟩ := scan_spec _ f _ (center_eq all nd bad outer T)
      (fun c => center_cost all bad outer T c big size) rest
    dsimp only
    rw [order,centers,eq,Nat.succ_mul,add_comm (k*_)]
    cases (probe f rest).1 with
    | none => exact ⟨rfl,le.trans (Nat.le_add_right _ _)⟩
    | some c =>
      obtain ⟨e,h⟩ := ih (rest.erase c) (T.filter fun x => c ∉ outer x)
      simp only [e]
      exact ⟨rfl,Nat.add_le_add le (h.trans
        (Nat.mul_le_mul_left k (Nat.mul_le_mul_right _ List.erase_sublist.length_le)))⟩

#print axioms scan_spec
#print axioms order_spec
end CorrelationClustering.Astra.Exec.Bits.Ratio
