import Polylog.Update

/-! Ordered half-open windows may have gaps. This module passes from
actual scalar coordinates to the rank-only selector and back. -/
namespace Polylog
open Finset
variable {V I : Type}

structure Windows (V I : Type) where
  y : I → V → ℚ
  start : I → ℕ → ℚ
  width : ℚ
  count : ℕ
  pos : 0 < width
  space : ∀ i j k, j < k → k < count → start i j + 3*width ≤ start i k

namespace Windows
variable (W : Windows V I)
def rank (i : I) (v : V) :=
  ((range W.count).filter fun j => W.start i j ≤ W.y i v).card

def left (a : I × ℕ) := W.start a.1 a.2
def live (w : List (I × ℕ)) (v : V) :=
  w.all fun a => decide (W.y a.1 v < W.left a + 3*W.width)

def member (w : List (I × ℕ)) (v : V) (a : I × ℕ) :=
  W.live w v && decide (W.left a ≤ W.y a.1 v)

theorem rank_le (i : I) (v : V) {j : ℕ} (hj : j < W.count) :
    W.rank i v ≤ j ↔ W.y i v < W.start i j := by
  let T := (range W.count).filter fun k => W.start i k ≤ W.y i v
  constructor
  · intro le
    by_contra! h
    have sub : range (j+1) ⊆ T := by
      intro k hk
      have hk' : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (hk'.trans_lt hj),?_⟩
      rcases hk'.eq_or_lt with rfl|lt
      · exact h
      · linarith [W.space i k j lt hj,W.pos]
    exact Nat.not_succ_le_self j ((card_range _).symm.le.trans ((card_le_card sub).trans le))
  · intro lt
    have sub : T ⊆ range j := by
      intro k hk
      obtain ⟨hk,e⟩ := mem_filter.mp hk
      apply mem_range.mpr
      by_contra! le
      rcases le.eq_or_lt with rfl|b
      · exact lt.not_ge e
      · linarith [W.space i j k b (mem_range.mp hk),W.pos]
    exact (card_le_card sub).trans_eq (card_range _)

theorem live_le (w : List (I × ℕ)) (v : V) (ok : W.live w v = true) :
    ∀ a ∈ w, W.rank a.1 v ≤ a.2+1 := by
  intro a ha
  have high : W.y a.1 v < W.left a + 3*W.width := of_decide_eq_true (List.all_eq_true.mp ok _ ha)
  unfold rank
  refine le_trans (card_le_card (t := range (a.2+1)) ?_) (card_range _).le
  intro k hk
  obtain ⟨hk,e⟩ := mem_filter.mp hk
  apply mem_range.mpr
  by_contra! h
  exact high.not_ge ((W.space _ _ _ h (mem_range.mp hk)).trans e)

theorem charge_eq (w : List (I × ℕ)) (v : V) (valid : ∀ a ∈ w, a.2 < W.count) :
    charge W.rank v w (W.live w v) = (w.filter (W.member w v)).length := by
  unfold charge member
  cases h : W.live w v with
  | false => simp
  | true =>
    simp only [Bool.true_and,ite_true]
    congr 1
    apply List.filter_congr
    intro a ha
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,gt_iff_lt,left]
    erw [decide_eq_true_eq]
    simpa only [not_le,not_lt] using not_congr (W.rank_le a.1 v (valid a ha))

def plan (S : Finset V) (l : List I) (e d : V → ℕ) (L R : ℕ) :=
  schedule S W.rank l e d L R

theorem plan_spec (S : Finset V) (l : List I) (e d : V → ℕ) {L R n : ℕ}
    (hn : 0 < n) (size : 2*n ≤ 2^L) (hR : 0 < R) (hr : R ≤ 4^L)
    (room : slots L R ≤ W.count) (tests : l.length ≤ n^2)
    (sum : ∑ v ∈ S, account e d R v ≤ n)
    (a : V) (ha : a ∈ S) (paid : d a ≤ R * (e a+1)) (pivot : ∀ i, W.rank i a = 0) :
    let w := W.plan S l e d L R
    w.map Prod.fst = l ∧ (∀ r ∈ w, r.2 < W.count) ∧
    ∑ v ∈ S, credit R (e v + (w.filter (W.member w v)).length)
      (d v + passCount W.rank v w) ≤ ∑ v ∈ S, account e d R v := by
  let w := W.plan S l e d L R
  obtain ⟨cov,rng,pay⟩ := schedule_spec S W.rank l e d L R hn size hR hr tests sum a ha paid pivot
  have valid : ∀ r ∈ w, r.2 < W.count := fun r h => (rng r h).trans_le room
  refine ⟨cov,valid,le_trans ?_ (pay (W.live w) (fun v _ => W.live_le w v))⟩
  refine sum_le_sum fun v _ => ?_
  change credit R (e v + (w.filter (W.member w v)).length) _ ≤ updated W.rank e d R w _ v
  rw [updated,W.charge_eq w v valid]

end Windows
end Polylog

