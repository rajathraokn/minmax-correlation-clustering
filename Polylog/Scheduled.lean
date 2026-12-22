import Polylog.Pivot
import Polylog.Ledger

/-! Forced-inside vertices get zero coordinates in the credit calculation.
Pool membership accounts for all other inactive vertices. Descend only
on the actual child domains. -/
namespace Polylog.Windows.Pivot
open Finset
variable {V I : Type} (P : Pivot V) (W : Windows V I)
    (w : List (I × ℕ)) (Z : Finset V)

def book : Windows V I := { W with
  y := fun i v => if P.mode v = .inside then 0 else W.y i v }

def child (a : I × ℕ) :=
  Z.filter (fun v => P.free v = true ∧ W.member w v a = true)

def localize [DecidableEq V] (rep : I × ℕ → V → V) :=
  fun a v => if v ∈ P.child W w Z a then rep a v else v

variable {P W w Z} {U : Finset V} {R L : ℕ}

theorem free_coord {v} (h : P.mode v = .free) (i : I) :
    (P.book W).y i v = W.y i v := by simp [book,h]

theorem book_member {v} (h : P.mode v = .free) (a : I × ℕ) :
    (P.book W).member w v a = W.member w v a := by
  apply Bool.eq_iff_iff.mpr
  simp only [member,live,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq,
    free_coord h]
  rfl

theorem book_pass {v} (h : P.mode v = .free) :
    passCount (P.book W).rank v w = passCount W.rank v w := by
  have eq (i : I) : (P.book W).rank i v = W.rank i v := by
    unfold rank
    refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
    rw [free_coord h]
    rfl
  simp only [passCount,List.all_eq_true,decide_eq_true_eq,eq]

theorem is_child (sig : P.Signals Z W) (valid : ∀ a ∈ w, a.2 < W.count)
    (a) (ha : a ∈ w) (v) :
    v ∈ P.child W w Z a ↔ v ∈ P.pool Z ∧ (P.book W).member w v a = true := by
  have pos : 0 < W.left a := lt_of_lt_of_le (by norm_num) (sig.layout a.1 a.2 (valid a ha)).1
  cases h : P.mode v with
  | free => simp [child,free,pool,active,h,book_member h,and_assoc]
  | outside => simp [child,free,pool,active,h]
  | inside =>
    have off : (P.book W).member w v a = false := by
      simp [member,book,h,left,show ¬W.start a.1 a.2 ≤ 0 from pos.not_ge]
    simp [child,free,pool,active,h,off]

theorem pivot_rank (g : P.Geometry Z) (sig : P.Signals Z W) :
    ∀ i, (P.book W).rank i P.center = 0 := by
  intro i
  simp only [rank,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro j hj
  have left := (sig.layout i j (mem_range.mp hj)).1
  change ¬ W.start i j ≤ (if P.mode P.center = .inside then 0 else W.y i P.center)
  by_cases ex : P.exc P.center = true
  · rw [ite_eq_left (g.pivot.2 ex)]
    linarith
  · simp only [fallback ex,reduceCtorEq,ite_false]
    have low := sig.low _ g.center (Bool.eq_false_iff.mpr ex)
      (by linarith [g.pos,g.self]) i
    linarith

/-- Every paying vertex leaves this call on this step. -/
theorem leaves (rep : I × ℕ → V → V) (valid : ∀ a ∈ w, a.2 < W.count)
    {v} (hv : v ∈ P.pool Z) (pay : passCount (P.book W).rank v w = 1) :
    (P.assemble W w rep).choose v = true := by
  obtain ⟨_,act⟩ := mem_filter.mp hv
  obtain ⟨lo,ne⟩ := Bool.and_eq_true_iff.mp act
  have low := of_decide_eq_true lo
  have no := of_decide_eq_true ne
  simp only [Split.choose,assemble]
  erw [ite_eq_left low]
  cases h : P.mode v with
  | inside => rfl
  | outside => exact (no h).elim
  | free =>
    rw [book_pass h] at pay
    exact W.peel_of_prefix _ rep v valid pay

def scheduled (P : Pivot V) (W : Windows V I) (Z : Finset V)
    (l : List I) (B : Ledger V) (L R : ℕ) :=
  (P.book W).plan (P.pool Z) l B.entries B.payments L R

theorem schedule_ok [DecidableEq V] (g : P.Geometry Z) (sig : P.Signals Z W) (sub : Z ⊆ U)
    (l : List I) (all : ∀ i, i ∈ l) (B : Ledger V)
    (credit : B.Within U R) (size : 2*U.card ≤ 2^L) (pos : 0 < R) (hr : R ≤ 4^L)
    (room : slots L R ≤ W.count) (tests : l.length ≤ U.card^2)
    (pay : B.payments P.center ≤ R*(B.entries P.center+1)) :
    let a := P.scheduled W Z l B L R
    (∀ i, i ∈ a.map Prod.fst) ∧ (∀ r ∈ a, r.2 < W.count) ∧
    (B.post (P.pool Z) (P.book W) a).Within U R := by
  obtain ⟨eq,rng,within⟩ := Ledger.post_ok (P.book W) l
    ((filter_subset _ Z).trans sub) credit size pos hr room tests
    P.center g.pivot.1 pay (pivot_rank g sig)
  exact ⟨fun i => eq.symm ▸ all i,rng,within⟩

theorem confined [DecidableEq V] (rep : I × ℕ → V → V)
    (small : ∀ a ∈ w, ∀ x ∈ P.child W w Z a,
      |W.y a.1 x - W.y a.1 (rep a x)| ≤ W.width/2) :
    ∀ a ∈ w, ∀ x, W.member w x a = true →
      |W.y a.1 x - W.y a.1 (P.localize W w Z rep a x)| ≤ W.width/2 := by
  intro a ha x _
  unfold localize
  split
  next b => exact small _ ha _ b
  next => simp; linarith [W.pos]

end Polylog.Windows.Pivot


