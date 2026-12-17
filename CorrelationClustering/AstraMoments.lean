import CorrelationClustering.AstraTree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A linear relaxation using joint separation events. At a history h the
entries are joint weights with h, so no LP constraint divides by a variable. -/
namespace CorrelationClustering.Astra
variable {V : Type*}

abbrev History (V : Type*) := List (Sym2 V)
abbrev Moments (V : Type*) := History V → JointSep V

/-- Only histories of length at most r are read. The empty history has
the usual positive budget. The other budgets are scaled by event mass. -/
structure Valid (J : Moments V) (pos : V → Finset V) (B : ℝ) (r : ℕ) : Prop where
  base : ∀ x, ∑ y ∈ pos x, (J []).sep x y ≤ B
  next : ∀ h : History V, h.length < r → ∀ a b x y,
    (J (s(a,b) :: h)).sep x y = (J h).S x y a b
  joint : ∀ h : History V, h.length < r → ∀ a b x,
    ∑ y ∈ pos x, (J h).S x y a b ≤ B * (J h).sep a b

namespace Moments
variable (J : Moments V) (F : Finset (Sym2 V)) (K : ℝ)

/-- The same coefficients are used at every history. Lean division by zero
gives zero contribution for a tree edge of zero separation probability. -/
noncomputable def avg (f : History V → ℝ) :=
  (f [] + ∑ e ∈ F, f [e] / (J []).edgeSep e) / K

theorem avg_mono (hk : 0 ≤ K) {f g : History V → ℝ}
    (h : ∀ l, f l ≤ g l) : avg J F K f ≤ avg J F K g := by
  apply div_le_div_of_nonneg_right _ hk
  apply add_le_add (h [])
  apply Finset.sum_le_sum
  intro e _
  apply div_le_div_of_nonneg_right (h [e])
  induction e using Sym2.ind with
  | h a b => exact (J []).sep_nonneg a b

theorem avg_add (f g : History V → ℝ) :
    avg J F K (fun l => f l + g l) = avg J F K f + avg J F K g := by
  simp only [avg,add_div,Finset.sum_add_distrib]
  ac_rfl

theorem avg_congr {f g : History V → ℝ}
    (h : ∀ l, l.length ≤ 1 → f l = g l) : avg J F K f = avg J F K g := by
  unfold avg
  rw [h [] (by simp)]
  congr 2
  exact Finset.sum_congr rfl fun e _ => by rw [h [e] (by simp)]

/-- Append the conditioning edge after the history so that prepending
the next event commutes with the mixture. -/
noncomputable def mix (hk : 0 ≤ K) : Moments V := fun h =>
  { S := fun a b c d => avg J F K fun l => (J (h ++ l)).S a b c d
    nonneg := by
      intro a b c d
      have z : avg J F K (fun _ => 0) = 0 := by simp [avg]
      exact z.symm.le.trans (avg_mono J F K hk fun l => (J (h ++ l)).nonneg a b c d)
    swap := fun a b c d => avg_congr J F K fun l _ => (J (h ++ l)).swap a b c d
    symm := fun a b c d => avg_congr J F K fun l _ => (J (h ++ l)).symm a b c d
    self_zero := by intros; simp [avg,JointSep.self_zero]
    tri := by
      intro a b c x y
      rw [← avg_add]
      exact avg_mono J F K hk fun l => (J (h ++ l)).tri a b c x y
    le_sep := fun a b c d => avg_mono J F K hk fun l => (J (h ++ l)).le_sep a b c d }

variable {J F K} {pos : V → Finset V} {B : ℝ} {r : ℕ}

theorem mix_distance (ok : Valid J pos B (r+1)) (hk : 0 ≤ K) (x y : V) :
    (mix J F K hk []).sep x y = (J []).mixture F K x y := by
  simp only [JointSep.sep,mix,avg,List.nil_append,JointSep.mixture]
  congr 2
  apply Finset.sum_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    change (J [s(a,b)]).sep x y / (J []).sep a b = (J []).cond a b x y
    rw [ok.next [] (by simp)]
    rfl

theorem cond_budget (ok : Valid J pos B (r+1)) (hB : 0 ≤ B) (x : V) (e : Sym2 V) :
    ∑ y ∈ pos x, (J []).edgeCond x y e ≤ B := by
  induction e using Sym2.ind with
  | h a b =>
    simp only [JointSep.edgeCond,Sym2.lift_mk,JointSep.cond,← Finset.sum_div]
    rcases (J []).sep_nonneg a b |>.lt_or_eq with h | h
    · exact (div_le_iff₀ h).mpr (ok.joint [] (by simp) a b x)
    · simpa [← h] using hB

theorem mix_valid (ok : Valid J pos B (r+1)) (hB : 0 ≤ B) (hk : 0 ≤ K)
    (edges : (F.card : ℝ) + 1 ≤ K) : Valid (mix J F K hk) pos B r where
  base x := by
    simp_rw [mix_distance ok]
    exact (J []).mixture_budget F edges hB x (pos x) (ok.base x)
      (fun e _ => cond_budget ok hB x e)
  next h len a b x y := by
    simp only [JointSep.sep,mix]
    apply avg_congr
    intro l hl
    exact ok.next (h ++ l) (by rw [List.length_append]; omega) a b x y
  joint h len a b x := by
    have grow (l : History V) (hl : l.length ≤ 1) :=
      ok.joint (h ++ l) (by rw [List.length_append]; omega) a b x
    simp only [mix,JointSep.sep,avg,← Finset.sum_div,Finset.sum_add_distrib,
      List.append_nil,← mul_div_assoc,mul_add]
    apply div_le_div_of_nonneg_right _ hk
    apply add_le_add (by simpa using grow [] (by simp))
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [← Finset.sum_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right (grow [e] (by simp))
    induction e using Sym2.ind with
    | h a b => exact (J []).sep_nonneg a b

#print axioms mix_distance
#print axioms mix_valid
end Moments
end CorrelationClustering.Astra
