import Polylog.ThroughRun

/-! A child only tests a coordinate on free vertices. Thus using the accounting coordinates in every comparison preserves all children, even for an arbitrary schedule. -/

namespace Polylog.Exact.WindowLogic
open Windows Finset
open Fund (rep first)

section
variable {V I : Type} (P : Pivot V) (W : Windows V I)
    (w : List (I × ℕ)) (Z : Finset V)

theorem free_mode {v : V} (hv : P.free v = true) : P.mode v = .free :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2

theorem child_book (a : I × ℕ) :
    P.child (P.book W) w Z a = P.child W w Z a := by
  ext v
  simp only [Pivot.child,mem_filter]
  by_cases hv : P.free v = true
  · rw [Pivot.book_member (free_mode P hv)]
  · simp [hv]

theorem rep_in_set [DecidableEq V] (order : List V) (f : V → ℕ) {v : V} (hv : v ∈ Z) :
    rep order Z f v ∈ Z := by
  unfold rep
  induction order with
  | nil => exact hv
  | cons u us ih =>
    rw [Fund.first]
    split
    next h => exact h.1
    next => exact ih
end

/-! The final decision uses a coordinate only in the free branch. The label table may be arbitrary outside its own child. -/

section
variable {V I : Type} [DecidableEq V] (P : Pivot V) (W : Windows V I)
    (w : List (I × ℕ)) (Z : Finset V) (cached : I × ℕ → V → Bool)

theorem result_book :
    result P (P.book W) w Z cached = result P W w Z cached := by
  funext v
  cases h : P.mode v with
  | inside => simp only [result,h]
  | outside => simp only [result,h]
  | free =>
    have same : allow (P.book W) Z cached v = allow W Z cached v := by
      funext a
      simp [allow,middle,Pivot.book,Windows.left,h]
      rfl
    simp only [result,h,same]
end

/-! One table of coordinates serves accounting, recursive domains and all side decisions. Even a missing representative falls back to a free vertex. -/

section
variable {V I : Type} [DecidableEq V] (P : Pivot V) (W : Windows V I)
    (w : List (I × ℕ)) (Z : Finset V) (order : List V) (label : I × ℕ → V → ℕ)

theorem side_book (cached : I × ℕ → V → Bool)
    (ok : ∀ a ∈ w, ∀ v ∈ P.child (P.book W) w Z a,
      cached a v = middle (P.book W) a (rep order (P.child (P.book W) w Z a) (label a) v)) :
    P.side W w Z (fun a => rep order (P.child W w Z a) (label a)) =
      result P (P.book W) w Z cached := by
  rw [result_book]
  apply side_eq
  intro a ha v hv
  have eq := ok a ha
  rw [child_book] at eq
  rw [eq v hv]
  have hr := rep_in_set _ order (label a) hv
  have free := free_mode P (mem_filter.mp hr).2.1
  simp only [middle,Pivot.free_coord free]
  rfl
end

end Polylog.Exact.WindowLogic
