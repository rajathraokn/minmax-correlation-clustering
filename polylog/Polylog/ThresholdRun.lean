import Polylog.OrdinalRun
import Polylog.ThroughRun

/-! One integer multiplier gives all three thresholds. The shift counts half windows and comparison at equality is inclusive. -/

namespace Polylog.Exact.DialBits
open Compile Work Fund Anchor Padded
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node node_injective)
open ActiveBits (atMost atMost_machine atMost_eq)
open JointBits (scale scale_eq scale_machine mul mul_eq mul_machine)
open ProbeBits (data leQ leQ_eq leQ_machine sieve sieve_machine sieve_eq sieve_set)
open QueryBits (rowAvg rowAvg_machine rowAvg_eq)
open BinaryRational (encode natWords natWords_bits natWords_computes)
open StripBits (plusQ plusQ_machine rowAt rowAt_machine rowAt_eq cheap cheap_machine cheap_eq)
attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset
attribute [local irreducible] StripBits.rowAt ProbeBits.sieve

section
def reached (shift : ℚ) (p k y : Word) :=
  let r := natWords p
  let base := plusQ r (scale 2 (natWords k))
  leQ (plusQ base (encode shift)) (mul (scale 8 r) y)

noncomputable def reached_machine (shift : ℚ) {a b d : Word → Word}
    (p : PolyComputes a) (k : PolyComputes b) (y : PolyComputes d) :
    PolyComputes (fun w => [reached shift (a w) (b w) (d w)]) :=
  let r := after p natWords_computes
  let base := plusQ_machine r (scale_machine 2 (after k natWords_computes))
  leQ_machine (plusQ_machine base (const_computes _)) (mul_machine (scale_machine 8 r) y)

theorem reached_eq {p : ℕ} {d : ℚ} (fit : 12*d*p = 1) (shift : ℚ) (k : ℕ) (y : ℚ) :
    reached shift p.bits k.bits (encode y) =
      decide (1/8+3*d*k+3*d/2*shift ≤ y) := by
  have pn : p ≠ 0 := by
    intro eq
    simp [eq] at fit
  have pos : 0 < (8:ℚ)*p := by positivity
  have e : 8*(p:ℚ)*(1/8+3*d*k+3*d/2*shift) = (p:ℚ)+2*k+shift := by
    have e₁ : 12*d*p*k = (k:ℚ) := by rw [fit,one_mul]
    have e₂ : 12*d*p*shift = shift := by rw [fit,one_mul]
    linarith only [e₁,e₂]
  simp only [reached,natWords_bits,scale_eq,StripBits.plusQ,BinaryRational.addWords_pair,
    mul_eq,leQ_eq]
  rw [decide_eq_decide,← e,mul_le_mul_iff_right₀ pos]
end

/-! Use the position in the retained list to recover the original start. Comparison is total even when the ordinal exceeds the number of available strips. -/

section
noncomputable def hits (shift : ℚ) (p xs j y : Word) :=
  reached shift p (slotWord p xs j) y

noncomputable def hits_machine (shift : ℚ) {a b c d : Word → Word}
    (p : PolyComputes a) (xs : PolyComputes b) (j : PolyComputes c) (y : PolyComputes d) :
    PolyComputes (fun w => [hits shift (a w) (b w) (c w) (d w)]) :=
  reached_machine shift p (slotWord_machine p xs j) y

variable {V I : Type} (B : Bank V I) (y : I → V → ℚ) (i : I) (j : ℕ) (v : V)

theorem lower_eq :
    hits 0 B.P.bits (setKey Nat.bits (B.available i)) j.bits (encode (y i v)) =
      decide ((B.windows y).start i j ≤ y i v) := by
  rw [hits,slotWord_eq,reached_eq B.fit,mul_zero,add_zero]
  rfl

theorem upper_eq :
    (!hits 2 B.P.bits (setKey Nat.bits (B.available i)) j.bits (encode (y i v))) =
      decide (y i v < (B.windows y).start i j + 3*B.width) := by
  rw [hits,slotWord_eq,reached_eq B.fit,div_mul_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_le,Bank.windows]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

theorem middle_eq :
    (!hits 1 B.P.bits (setKey Nat.bits (B.available i)) j.bits (encode (y i v))) =
      WindowLogic.middle (B.windows y) (i,j) v := by
  rw [hits,slotWord_eq,reached_eq B.fit,mul_one]
  apply Bool.eq_iff_iff.mpr
  simp only [WindowLogic.middle,Windows.left,Bank.windows,Bool.not_eq_true',
    decide_eq_false_iff_not,not_le]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
end

/-! Evaluate a rank with one filter on the abstract count. No search invariant or truncation identity is required. -/

section
noncomputable def lowerTest (w : Word) :=
  let env := extractPrefix w
  hits 0 (items env) (context env) (discardPrefix w) (accum env)

noncomputable def lowerTest_machine : PolyComputes (fun w => [lowerTest w]) :=
  let e := extractPrefix_computes
  hits_machine 0 (after e items_computes) (after e context_computes)
    discardPrefix_computes (after e accum_computes)

noncomputable def indexOf (p xs count y : Word) :=
  amount (sieve lowerTest (pack p xs y) count)

noncomputable def indexOf_machine {a b c d : Word → Word}
    (p : PolyComputes a) (xs : PolyComputes b) (count : PolyComputes c) (y : PolyComputes d) :
    PolyComputes (fun w => indexOf (a w) (b w) (c w) (d w)) :=
  after (sieve_machine lowerTest_machine (pack_computes p xs y) count) amount_machine

theorem indexOf_eq {V I : Type} (B : Bank V I) (y : I → V → ℚ) (i : I) (v : V) :
    indexOf B.P.bits (setKey Nat.bits (B.available i))
      (listKey Nat.bits (List.range B.count)) (encode (y i v)) =
      ((B.windows y).rank i v).bits := by
  let env := pack B.P.bits (setKey Nat.bits (B.available i)) (encode (y i v))
  have ok : ∀ j ∈ Finset.range B.count, lowerTest (pairBits (env,j.bits)) =
      decide ((B.windows y).start i j ≤ y i v) := by
    intro j _
    simp only [lowerTest,env,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,
      context_pack,accum_pack,lower_eq B y i j v]
  have ord : listKey Nat.bits (List.range B.count) = setKey Nat.bits (Finset.range B.count) := by
    rw [setKey,Finset.sort_range]
  rw [indexOf,ord,sieve_set Nat.bits (Finset.range B.count)
    (fun j => (B.windows y).start i j ≤ y i v) ok,amount_eq]
  rfl
end

end Polylog.Exact.DialBits
