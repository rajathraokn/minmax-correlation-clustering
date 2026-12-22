import Polylog.Record

namespace Polylog.Fund
open Finset Windows Shared
variable {V : Type} [DecidableEq V] {P : Plan V} {s : State V} {D : Record V}
    {f : Slot → V → ℕ} {u v : V} {Z : Finset V} {i : Slot} {Q : Pivot V} {w : ℚ}

omit [DecidableEq V] in
theorem paid_of_row {d : Matrix V} {U : Finset V} {k : ℚ}
    (good : Basic P.G P.B U 1 d) (hu : u ∈ U) (hv : v ∈ U)
    (dom : ∀ x ∈ U, ∀ y ∈ U, d x y ≤ s.score x y)
    (priced : 1 ≤ P.rate*k) (hit : k ≤ d u v) : Paid P s u v := by
  have up : 0 ≤ (P.rate:ℚ) := Nat.cast_nonneg _
  have rev : k ≤ d v u := hit.trans_eq (good.sym hu hv)
  exact ⟨priced.trans (mul_le_mul_of_nonneg_left (hit.trans (dom _ hu _ hv)) up),
    priced.trans (mul_le_mul_of_nonneg_left (rev.trans (dom _ hv _ hu)) up)⟩

theorem Record.Available.source {order : List V}
    (h : D.Available P f s) (ready : D.Ready P) (sub : Z ⊆ D.U)
    (test : i ∈ D.tests) (dist : Q.d = D.d) (shared : Q.t = D.t i)
    (ord : ∀ x ∈ D.U, x ∈ order)
    (old : ∀ u ∈ Z, Q.exc u = true →
      i ∈ D.old ∧ u ∈ D.X i ∧ Q.old u = rep order (D.X i) (f i) u)
    (level : 1 ≤ P.L) (scale : P.Scaled D.m D.τ)
    (j : i ≤ D.m) (rad : Q.r * Plan.C^i = D.τ) (pos : 0 ≤ Q.r)
    (width : P.denom*w = 1) : Source P s Z Q w := by
  have b := ready.bundle
  obtain ⟨direct,price⟩ := Plan.price_test level (scale.radial j rad pos) width
  refine ⟨fun x hx y hy d => ?_,fun x hx y hy d => ?_,fun x hx y hy ex ey ne => ?_⟩
  · rw [dist] at d
    exact paid_of_row b.root (sub hx) (sub hy) (fun u hu v hv =>
      (b.dominates hu hv).1.trans (h.score u v)) direct d
  · rw [shared] at d
    exact paid_of_row (b.joint i test) (sub hx) (sub hy) (fun u hu v hv =>
      ((b.dominates hu hv).2 i test).trans (h.score u v)) price d
  · obtain ⟨hi,ux,rx⟩ := old x hx ex
    obtain ⟨_,uy,ry⟩ := old y hy ey
    rw [rx,ry] at ne
    exact ((h.old i hi).representatives
      (fun z hz => ord z (ready.sub i hi hz))).2 x ux y uy ne

omit [DecidableEq V] in
theorem mesh {I : Type} {A : Padded.Bank V I} (slots : A.P = 400*P.L*P.R) :
    P.denom*A.width = 1 := by
  have e := A.fit
  rw [slots] at e
  unfold Plan.denom
  push_cast at e
  linarith only [e]

end Polylog.Fund


