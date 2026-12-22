import Polylog.Available
import Polylog.Signals

/-! A prepared pivot can actually run the deterministic selector,
reserve its credit, request just the required child subdomains, and
then classify the peeled part with the returned representatives. -/
namespace Polylog.Anchor.Scene.Family
open Finset Shared Windows
variable {V I : Type} [DecidableEq V] {F : Scene V} {J : Family (V := V) I}
    {Z : Finset V} {G : Graph V} {B : ℚ} {A : Padded.Bank V I}
    {y : I → V → ℚ} {E : Finset V} {L R : ℕ}

structure Snapshot (F : Scene V) (J : Family (V := V) I) (A : Padded.Bank V I)
    (Z E : Finset V) : Prop where
  old : A.pts = F.localSet J.c
  baseline : ∀ i u, A.y₀ i u = avg (F.A J.c) (J.e₀ i u)
  marks : ∀ u ∈ Z, u ∉ E → J.exc u = false
  quota : 2*A.H*E.card ≤ A.s

theorem child_subset (p : J.Prepared F Z (A.windows y) G B) (snap : Snapshot F J A Z E)
    {w : List (I × ℕ)} {a : I × ℕ} (ha : a ∈ w) :
    (J.pivot F).child (A.windows y) w Z a ⊆ A.domain E a := by
  intro u hu
  obtain ⟨uz,free,hit⟩ := mem_filter.mp hu
  apply A.present ha hit
  intro un
  have reg := snap.marks u uz un
  have v := p.valid
  obtain ⟨_,sub,big,ne⟩ := v.info p.anchor
  constructor
  · rw [snap.old]
    have low := of_decide_eq_true (Bool.and_eq_true_iff.mp free).1
    exact v.available (p.sub p.center) p.anchor p.near (p.sub uz) (p.oldReg _ uz reg) low.le
  · have d := stable_row (d := J.e a.1) (d₀ := J.e₀ a.1) u ne big v.bp A.pos
      ((sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans
        (p.stable u uz reg a.1))
    have step : y a.1 u = avg (F.A J.c) (J.e a.1 u) := p.values a.1 u
    rw [step,snap.baseline]
    exact d.trans (by linarith [A.pos])

theorem Prepared.child_small {W : Windows V I} (p : J.Prepared F Z W G B)
    {w : List (I × ℕ)} (f : I × ℕ → V → V)
    (rep : ∀ a ∈ w, ∀ u ∈ (J.pivot F).child W w Z a,
      f a u ∈ F.Y ∧ J.e a.1 u (f a u) ≤ W.width/4) :
    ∀ a ∈ w, ∀ u ∈ (J.pivot F).child W w Z a,
      |W.y a.1 u - W.y a.1 (f a u)| ≤ W.width/2 := by
  intro a ha u hu
  obtain ⟨_,sub,_,ne⟩ := p.valid.info p.anchor
  obtain ⟨mem,small⟩ := rep _ ha _ hu
  rw [p.values,p.values]
  exact ((p.test a.1).mean_lip ne (sub.trans p.valid.grows)
    (p.sub (mem_filter.mp hu).1) mem).trans (by linarith [W.pos])

/-- The order of quantifiers is significant. The selected windows and
the updated account are fixed before any new child partition is run. -/
theorem execute (p : J.Prepared F Z (A.windows y) G B) (snap : Snapshot F J A Z E)
    {τ : ℚ} (le : F.radius ≤ τ) (sub : Z ⊆ G.verts)
    (l : List I) (all : ∀ i, i ∈ l) (ledger : Ledger V)
    (credit : ledger.Within G.verts R) (size : 2*G.verts.card ≤ 2^L)
    (pos : 0 < R) (hr : R ≤ 4^L) (slots : A.P = 400*L*R) (hh : A.H ≤ 2*L)
    (tests : l.length ≤ G.verts.card^2)
    (pay : ledger.payments J.center ≤ R*(ledger.entries J.center+1)) :
    let P := J.pivot F
    let W := A.windows y
    let w := P.scheduled W Z l ledger L R
    (ledger.post (P.pool Z) (P.book W) w).Within G.verts R ∧
    (∀ a ∈ w, P.child W w Z a ⊆ A.domain E a ∧ A.H*(A.domain E a).card ≤ A.s) ∧
    ∀ f : I × ℕ → V → V, (∀ a ∈ w, ∀ u ∈ P.child W w Z a,
      f a u ∈ F.Y ∧ J.e a.1 u (f a u) ≤ W.width/4) → P.Outcome W w Z f τ := by
  obtain ⟨cover,valid,ok⟩ := Pivot.schedule_ok p.geometry p.signals sub l all ledger credit
    size pos hr (A.room pos slots hh) tests pay
  refine ⟨ok,fun a ha => ⟨child_subset p snap ha,A.capacity (valid a ha) E snap.quota⟩,?_⟩
  intro f h
  exact Pivot.resolve p.geometry p.signals le cover valid (p.child_small f h)

end Polylog.Anchor.Scene.Family
