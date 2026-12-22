import Polylog.Scheduled

/-! The selected split charges precisely its scheduled child domains.
The output includes each charge or descent witness, and the credit
guarantee accounts for every overlapping entry before recursion. -/
namespace Polylog.Windows.Pivot
open Finset
variable {V I : Type} [DecidableEq V] (P : Pivot V) (W : Windows V I)
    (w : List (I × ℕ)) (Z : Finset V) (rep : I × ℕ → V → V)

def side := (P.assemble W w (P.localize W w Z rep)).choose

def cause (u v : V) :=
  P.r/65536 ≤ P.d u v ∨
  (P.exc u = true ∧ P.exc v = true ∧ P.old u ≠ P.old v) ∨
  P.r/32*W.width ≤ P.t u v ∨
  ∃ a ∈ w, u ∈ P.child W w Z a ∧ v ∈ P.child W w Z a ∧ rep a u ≠ rep a v

structure Outcome (τ : ℚ) : Prop where
  center : P.side W w Z rep P.center = true
  diameter : ∀ u ∈ Z, ∀ v ∈ Z, P.side W w Z rep u = true →
    P.side W w Z rep v = true → P.d u v < τ
  crossing : ∀ u ∈ Z, ∀ v ∈ Z, P.side W w Z rep u = true →
    P.side W w Z rep v = false → P.cause W w Z rep u v
  pays : ∀ v ∈ P.pool Z, passCount (P.book W).rank v w = 1 →
    P.side W w Z rep v = true
  exactEntry : ∀ a ∈ w, ∀ v, v ∈ P.child W w Z a ↔
    v ∈ P.pool Z ∧ (P.book W).member w v a = true

variable {P W w Z rep} {τ : ℚ} {L R : ℕ}

theorem resolve (g : P.Geometry Z) (sig : P.Signals Z W)
    (le : P.r ≤ τ) (cover : ∀ i, i ∈ w.map Prod.fst) (valid : ∀ a ∈ w, a.2 < W.count)
    (small : ∀ a ∈ w, ∀ x ∈ P.child W w Z a,
      |W.y a.1 x - W.y a.1 (rep a x)| ≤ W.width/2) :
    P.Outcome W w Z rep τ := by
  let f := P.localize W w Z rep
  have ok := ready g sig f cover valid (confined rep small)
  refine ⟨keeps_center g ok,fun u hu v hv h k => (diameter g ok hu hv h k).trans_le le,
    ?_,fun v hv pay => leaves f valid hv pay,is_child sig valid⟩
  intro u hu v hv yes no
  rcases Split.detailed ok hu hv yes no with d|e|t|⟨bu,bv,fu,fv,a,ha,mu,mv,diff⟩
  · exact .inl d
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl t))
  · have eligible (x) (hx : x ∈ Z) (b : P.rad x < P.r/4) (m : P.mode x = .free)
        (hit : W.member w x a = true) : x ∈ P.child W w Z a :=
      mem_filter.mpr ⟨hx,by simp [free,b,m,hit]⟩
    have ux := eligible u hu bu fu mu
    have vx := eligible v hv bv fv mv
    refine .inr (.inr (.inr ⟨a,ha,ux,vx,?_⟩))
    change f a u ≠ f a v at diff
    simpa [f,localize,ux,vx] using diff

theorem perform {U : Finset V} (g : P.Geometry Z) (sig : P.Signals Z W)
    (le : P.r ≤ τ) (sub : Z ⊆ U) (l : List I) (all : ∀ i, i ∈ l)
    (B : Ledger V) (credit : B.Within U R) (size : 2*U.card ≤ 2^L)
    (pos : 0 < R) (hr : R ≤ 4^L) (room : slots L R ≤ W.count)
    (tests : l.length ≤ U.card^2) (pay : B.payments P.center ≤ R*(B.entries P.center+1)) :
    let a := P.scheduled W Z l B L R
    (B.post (P.pool Z) (P.book W) a).Within U R ∧
    ∀ f : I × ℕ → V → V, (∀ j ∈ a, ∀ x ∈ P.child W a Z j,
        |W.y j.1 x - W.y j.1 (f j x)| ≤ W.width/2) → P.Outcome W a Z f τ := by
  obtain ⟨cover,valid,ok⟩ :=
    schedule_ok g sig sub l all B credit size pos hr room tests pay
  exact ⟨ok,fun _ small => resolve g sig le cover valid small⟩

end Polylog.Windows.Pivot
