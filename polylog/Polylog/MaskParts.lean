import Polylog.VoteState
import Polylog.FixedInput

/-! A partially filled history describes the trial face. Every position
past its end acts as a rejection. This convention covers initial,
intermediate and final questions with the same formula. -/
namespace Polylog.Exact.Faces
open Votes
variable {I K : Type} [DecidableEq I] [DecidableEq K] (bs : List Bool)

def fromIndex : List (Offer I K) → ℕ → Call I K → Call I K
  | [],_,s => s
  | a::l,i,s => fromIndex l (i+1) (follow s (a,enabled bs i))

theorem fromIndex_zip (l : List (Offer I K)) (i : ℕ) (s : Call I K) :
    fromIndex bs l i s = (l.zip (bs.drop i)).foldl follow s := by
  induction l generalizing i s with
  | nil => simp [fromIndex]
  | cons a l ih =>
    rw [fromIndex,ih]
    have at_i : enabled bs i = (bs.drop i)[0]?.getD false := by
      simp only [enabled,List.getElem?_drop,Nat.add_zero]
    rw [at_i,← List.drop_drop]
    cases bs.drop i <;> simp [follow]

theorem fromIndex_append (xs ys : List (Offer I K)) (i : ℕ) (s : Call I K) :
    fromIndex bs (xs++ys) i s =
      fromIndex bs ys (i+xs.length) (fromIndex bs xs i s) := by
  induction xs generalizing i s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,fromIndex,fromIndex,ih,List.length_cons]
    rw [show i+1+xs.length = i+(xs.length+1) by omega]

theorem flag_cost (xs : List (I ⊕ K)) (i : ℕ) (s : Call I K) :
    (fromIndex bs (xs.map Sum.inr) i s).2 = s.2 := by
  induction xs generalizing i s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,fromIndex,ih]
    simp only [follow,propose]
    split <;> rfl

theorem flag_in (xs : List (I ⊕ K)) (nd : xs.Nodup) (i : ℕ) (s : Call I K) (x : I ⊕ K) :
    x ∈ (fromIndex bs (xs.map Sum.inr) i s).1 ↔
      x ∈ s.1 ∨ (x ∈ xs ∧ enabled bs (i+xs.idxOf x) = true) := by
  induction xs generalizing i s with
  | nil => simp [fromIndex]
  | cons a xs ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,fromIndex,ih nd]
    by_cases h : a = x
    · subst a
      cases hb : enabled bs i <;> simp [follow,propose,hb,na,or_comm]
    · have shift : i+1+xs.idxOf x = i+(xs.idxOf x+1) := by omega
      rw [shift]
      cases hb : enabled bs i <;> simp [follow,propose,h,Ne.symm h]

def amounts (ws : List ℕ) (i : ℕ) := (ws.zipIdx i).map Prod.swap

theorem price_part (ws : List ℕ) (i : ℕ) (s : Call I K) (h : ws.sum ≤ s.2) :
    let t := fromIndex bs (ws.map Sum.inl) i s
    t.1 = s.1 ∧ (t.2:ℚ) = (s.2:ℚ) + ((amounts ws i).map (Layout.delta bs)).sum := by
  induction ws generalizing i s with
  | nil => simp [fromIndex,amounts]
  | cons w ws ih =>
    rw [List.sum_cons] at h
    have cons : amounts (w::ws) i = (i,w) :: amounts ws (i+1) := rfl
    simp only [List.map_cons,fromIndex,cons,List.sum_cons,follow,propose,Layout.delta]
    cases b : enabled bs i
    · simpa only [Bool.false_eq_true,ite_false,zero_add] using ih (i+1) s (by omega)
    · have rest := ih (i+1) (s.1,s.2-w) (by dsimp; omega)
      simp only [ite_true,rest.1,rest.2,Nat.cast_sub (show w ≤ s.2 by omega),true_and]
      ring

end Polylog.Exact.Faces
