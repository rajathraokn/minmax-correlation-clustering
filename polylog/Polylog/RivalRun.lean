import Polylog.BitCostRun
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.EquivFin

/-! A comparison partition need only be an equivalence on the listed vertices. Number its classes on this finite subtype, independently of names used by the output machine. -/

namespace Polylog.Exact.Output
open Compile Polylog.Units
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Turing Polynomial Finset

section
variable {V : Type} (G : Graph V)

structure Admissible (R : V → V → Prop) : Prop where
  refl : ∀ u ∈ G.verts, R u u
  symm : ∀ u ∈ G.verts, ∀ v ∈ G.verts, R u v → R v u
  trans : ∀ u ∈ G.verts, ∀ v ∈ G.verts, ∀ w ∈ G.verts, R u v → R v w → R u w
  apart : ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.hard u v → ¬ R u v

theorem label_classes {R : V → V → Prop} (h : Admissible G R) :
    ∃ f : V → ℕ, G.feasible f ∧ (∀ u ∈ G.verts, f u < G.verts.card) ∧
      ∀ u ∈ G.verts, ∀ v ∈ G.verts, (f u = f v ↔ R u v) := by
  classical
  let s : Setoid G.verts := ⟨fun a b => R a.val b.val,
    ⟨fun a => h.refl a.val a.property,
      fun {a b} e => h.symm _ a.property _ b.property e,
      fun {a b c} e d => h.trans _ a.property _ b.property _ c.property e d⟩⟩
  let e := Fintype.equivFin (Quotient s)
  let f := fun u => if hu : u ∈ G.verts then (e (Quotient.mk s ⟨u,hu⟩)).val else 0
  have eq : ∀ u ∈ G.verts, ∀ v ∈ G.verts, (f u = f v ↔ R u v) := by
    intro u hu v hv
    simp only [f,dite_eq_left hu,dite_eq_left hv]
    rw [Fin.val_inj,e.apply_eq_iff_eq,Quotient.eq]
    rfl
  refine ⟨f,?_,?_,eq⟩
  · intro u hu v hv hard same
    exact h.apart u hu v hv hard ((eq u hu v hv).mp same)
  · intro u hu
    simp only [f,dite_eq_left hu]
    exact ((e _).isLt.trans_le (Fintype.card_quotient_le s)).trans_eq (Fintype.card_coe _)

theorem feasible_iff_no_loops :
    (∃ h, G.feasible h) ↔ ∀ u ∈ G.verts, ¬ G.hard u u := by
  constructor
  · rintro ⟨f,h⟩ u hu loop
    exact h u hu u hu loop rfl
  · intro noLoop
    have singletons : Admissible G Eq := by
      refine ⟨fun _ _ => rfl,fun _ _ _ _ => Eq.symm,fun _ _ _ _ _ _ => Eq.trans,?_⟩
      intro u hu v _ hard same
      subst v
      exact noLoop u hu hard
    obtain ⟨f,h,_⟩ := label_classes G singletons
    exact ⟨f,h⟩
end

/-! Compare with any common upper bound on the row sums of a feasible partition. A queried vertex supplies nonemptiness whenever an attaining vertex is needed. -/

section
variable {V : Type} [LinearOrder V] {G : Graph V} {ε : ℝ} {out : Word}

theorem against_labels (ok : Correct G ε out) {f : V → ℕ} (feasible : G.feasible f)
    {B : ℚ} (upper : ∀ u ∈ G.verts, G.load f u ≤ B) :
    ∀ u ∈ G.verts, (G.load (decode G out) u : ℝ) ≤
      Induced.factor ε * Real.log (2*(G.verts.card:ℝ))^(3+ε) * (B : ℝ) := by
  intro u hu
  obtain ⟨_,_,g,opt,bound⟩ := ok
  have lhs : (G.load (decode G out) u : ℝ) ≤ (worst G (decode G out) : ℝ) := by
    exact_mod_cast load_le G (decode G out) u hu
  obtain ⟨v,hv,eq⟩ := attained G f ⟨u,hu⟩
  have rhs : worst G g ≤ B := (opt.2 f feasible).trans (eq.le.trans (upper v hv))
  have coeff : 0 ≤ Induced.factor ε := by
    have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold Induced.factor
    positivity
  have nonneg := mul_nonneg coeff
    (Real.rpow_nonneg (Induced.log_nonneg G.verts.card) (3+ε))
  exact lhs.trans (bound.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast rhs) nonneg))

theorem against_partition (ok : Correct G ε out)
    (R : V → V → Prop) [DecidableRel R] (legal : Admissible G R) (B : ℚ)
    (upper : ∀ u ∈ G.verts, (∑ v ∈ G.verts, if R u v then G.neg u v else G.pos u v) ≤ B) :
    ∀ u ∈ G.verts, (G.load (decode G out) u : ℝ) ≤
      Induced.factor ε * Real.log (2*(G.verts.card:ℝ))^(3+ε) * (B : ℝ) := by
  obtain ⟨f,feasible,_,eq⟩ := label_classes G legal
  refine against_labels ok feasible (fun u hu => le_trans ?_ (upper u hu))
  apply le_of_eq
  unfold Graph.load
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [eq u hu v hv]
end

/-! The zero-cost conclusion forces every strictly positive pairwise preference. A missing edge imposes neither preference. No division by a benchmark cost occurs. -/

section
variable {V : Type} {G : Graph V}

def ExactPairs (G : Graph V) (f : V → ℕ) :=
  ∀ u ∈ G.verts, ∀ v ∈ G.verts,
    (0 < G.pos u v → f u = f v) ∧ (0 < G.neg u v → f u ≠ f v)

theorem exactPairs_iff (f : V → ℕ) :
    ExactPairs G f ↔ ∀ u ∈ G.verts, G.load f u ≤ 0 := by
  constructor
  · intro pairs u hu
    apply le_of_eq
    unfold Graph.load
    refine Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨pos,neg⟩ := pairs u hu v hv
    split_ifs with same
    · exact le_antisymm (not_lt.mp fun hn => neg hn same) (G.neg_nn u v)
    · exact le_antisymm (not_lt.mp fun hp => same (pos hp)) (G.pos_nn u v)
  · intro rows u hu v hv
    let pay := fun w => if f u = f w then G.neg u w else G.pos u w
    have nonneg : ∀ w ∈ G.verts, 0 ≤ pay w := by
      intro w _
      dsimp only [pay]
      split
      · exact G.neg_nn u w
      · exact G.pos_nn u w
    have le : pay v ≤ 0 := (Finset.single_le_sum nonneg hv).trans (rows u hu)
    dsimp only [pay] at le
    constructor
    · intro hp
      by_contra diff
      rw [ite_eq_right diff] at le
      exact hp.not_ge le
    · intro hn same
      rw [ite_eq_left same] at le
      exact hn.not_ge le

theorem perfect_output [LinearOrder V] {ε : ℝ} {out : Word}
    (ok : Correct G ε out) {f : V → ℕ} (feasible : G.feasible f) (p : ExactPairs G f) :
    ExactPairs G (decode G out) := by
  refine (exactPairs_iff _).mpr ?_
  intro u hu
  have le := against_labels ok feasible ((exactPairs_iff f).mp p) u hu
  rw [Rat.cast_zero,mul_zero] at le
  exact_mod_cast le
end

end Polylog.Exact.Output
