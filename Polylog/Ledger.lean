import Polylog.Peel
import Polylog.Old

/-! A global credit history. The caller can update only a subset
of vertices at a time. Children are charged when scheduled. -/
namespace Polylog
open Finset
variable {V I : Type}

structure Ledger (V : Type) where
  entries : V → ℕ
  payments : V → ℕ

namespace Ledger
variable (B : Ledger V)
def start : Ledger V := ⟨fun _ => 0, fun _ => 0⟩
def balance (R : ℕ) := account B.entries B.payments R

def post [DecidableEq V] (S : Finset V) (W : Windows V I) (w : List (I × ℕ)) :
    Ledger V where
  entries v := B.entries v + if v ∈ S then (w.filter (W.member w v)).length else 0
  payments v := B.payments v + if v ∈ S then passCount W.rank v w else 0

def Within (U : Finset V) (R : ℕ) :=
  ∑ v ∈ U, B.balance R v ≤ U.card

theorem initial (U : Finset V) (R : ℕ) : (start : Ledger V).Within U R := by
  simp [Within,start,balance,account,credit]

variable {B} {U S : Finset V} {R L : ℕ}

theorem restrict (ok : B.Within U R) (sub : S ⊆ U) (pos : 0 < R) :
    ∑ v ∈ S, B.balance R v ≤ U.card :=
  (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => credit_nn pos _ _).trans ok

theorem post_ok [DecidableEq V] (W : Windows V I) (l : List I) (sub : S ⊆ U)
    (ok : B.Within U R) (size : 2*U.card ≤ 2^L) (pos : 0 < R) (hr : R ≤ 4^L)
    (room : slots L R ≤ W.count) (tests : l.length ≤ U.card^2)
    (a : V) (ha : a ∈ S) (pay : B.payments a ≤ R * (B.entries a + 1))
    (pivot : ∀ i, W.rank i a = 0) :
    let w := W.plan S l B.entries B.payments L R
    w.map Prod.fst = l ∧ (∀ r ∈ w, r.2 < W.count) ∧ (B.post S W w).Within U R := by
  let w := W.plan S l B.entries B.payments L R
  have hn := card_pos.mpr (show U.Nonempty from ⟨a,sub ha⟩)
  obtain ⟨cov,rng,le⟩ := W.plan_spec S l B.entries B.payments hn size pos hr room tests
    (restrict ok sub pos) a ha pay pivot
  refine ⟨cov,rng,le_trans ?_ ok⟩
  change (∑ v ∈ U, (B.post S W w).balance R v) ≤ ∑ v ∈ U, B.balance R v
  rw [← sum_sdiff sub,← sum_sdiff sub]
  refine add_le_add (le_of_eq (sum_congr rfl fun v hv => ?_)) ?_
  · simp [balance,account,post,(mem_sdiff.mp hv).2]
  · refine le_trans (le_of_eq (sum_congr rfl fun v hv => ?_)) le
    simp [balance,account,post,hv,w]

theorem total_calls {J : ℕ} (ok : B.Within U (4^J)) (size : 2*U.card ≤ 2^L)
    (u : V) (hu : u ∈ U) (blocks : ℕ → ℕ)
    (valid : ∀ i < B.entries u+1, Old.Block J (blocks i))
    (pay : B.payments u ≤ ∑ i ∈ range (B.entries u+1), blocks i) :
    (∑ i ∈ range (B.entries u+1), blocks i) ≤ 4^J*(L+1) := by
  have pos : 0 < 4^J := by positivity
  have cap : B.balance (4^J) u ≤ U.card :=
    (single_le_sum (f := B.balance (4^J)) (fun _ _ => credit_nn pos _ _) hu).trans ok
  have cnt := Old.calls blocks valid
  have bound := entries_le pos (pay.trans cnt) cap size
  exact cnt.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ bound))

end Ledger
end Polylog
