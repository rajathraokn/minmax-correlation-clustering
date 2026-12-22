import Polylog.LadderRun

/-! Binary rank comparisons give the two exact factors. A single flag chooses between the prefix and upper factors. -/

namespace Polylog.Exact.ScoreBits
open Compile Work Fund
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open Fund.Packed (rational rational_eq rational_length)
open Fund.Packed.Numeric (scalars input_bits sumWords sum_machine sum_correct)
open BinaryRational (encode)
open JointBits (mul mul_machine mul_eq scale scale_machine scale_eq)
open ProbeBits (leQ leQ_machine leQ_eq)
open ReadBits (firstCode firstCode_machine firstCode_eq everyRow everyRow_machine everyRow_eq)
attribute [local irreducible] WordList.mapWith
open ActiveBits (atMost atMost_eq atMost_machine)
open ScaleInput (add add_eq prod prod_eq)
open StripBits (plusQ plusQ_machine)
attribute [local irreducible] JointBits.mul JointBits.scale ProbeBits.leQ

section
def factor (upper : Bool) : ℕ → ℕ → ℚ := if upper then bump else below

def indicator (h j : Word) := if ActiveBits.atMost h j then encode 1 else encode 0

noncomputable def indicator_machine {a b : Word → Word} (h : PolyComputes a) (j : PolyComputes b) :
    PolyComputes (fun w => indicator (a w) (b w)) :=
  (ActiveBits.atMost_machine h j).cond (const_computes (encode 1)) (const_computes (encode 0))

def boundary (h j : Word) :=
  if Agree.test (pairBits (h,add j (Nat.bits 1))) then encode 4 else encode 0

noncomputable def boundary_machine {a b : Word → Word} (h : PolyComputes a) (j : PolyComputes b) :
    PolyComputes (fun w => boundary (a w) (b w)) :=
  let next := NatOps.add j (const_computes (Nat.bits 1))
  let same := after (h.pair next) Agree.machine
  same.cond (const_computes (encode 4)) (const_computes (encode 0))

def factorWord (upper : Bool) (h j : Word) :=
  if upper then plusQ (indicator h j) (boundary h j) else indicator h j

noncomputable def factorWord_machine (upper : Bool) {a b : Word → Word}
    (h : PolyComputes a) (j : PolyComputes b) :
    PolyComputes (fun w => factorWord upper (a w) (b w)) := by
  cases upper
  · exact indicator_machine h j
  · let m := plusQ_machine (indicator_machine h j) (boundary_machine h j)
    exact m

theorem indicator_eq (h j : ℕ) : indicator h.bits j.bits = encode (below h j) := by
  by_cases le : h ≤ j <;> simp [indicator,ActiveBits.atMost_eq,below,le]

theorem boundary_eq (h j : ℕ) :
    boundary h.bits j.bits = encode (if h = j+1 then 4 else 0) := by
  rw [boundary,Agree.pair,ScaleInput.add_eq]
  simp only [decide_eq_true_eq,bits_injection.eq_iff]
  split <;> rfl

theorem factorWord_eq (upper : Bool) (h j : ℕ) :
    factorWord upper h.bits j.bits = encode (factor upper h j) := by
  cases upper
  · exact indicator_eq h j
  · simp only [factorWord,factor,↓reduceIte,indicator_eq,boundary_eq,plusQ,
      BinaryRational.addWords_pair,bump]
end

/-! The exponent clock is bounded by the enumerated offset range. Three binary tails give floor division by eight. -/

section
def eighth (z : Word) := z.tail.tail.tail

noncomputable def eighth_machine : PolyComputes eighth :=
  let t := WordOperations.tail_computes
  let m := after (after t t) t
  m

theorem eighth_eq (z : ℕ) : eighth z.bits = (z/8).bits := by
  simp only [eighth,← Nat.div2_bits_eq_tail,Nat.div2_val]
  congr 1
  omega

noncomputable def weightAt (clock z : Word) :=
  powerQ (encode 2) (Fill.run Fill.reach (eighth z) clock)

noncomputable def weightAt_machine {a b : Word → Word} (c : PolyComputes a) (z : PolyComputes b) :
    PolyComputes (fun w => weightAt (a w) (b w)) :=
  powerQ_machine (const_computes (encode 2))
    (Fill.run_machine Fill.reach_machine (after z eighth_machine) c)

theorem weightAt_eq (clock : Word) (z : ℕ) (hz : z < clock.length) :
    weightAt clock z.bits = encode (wt z) := by
  rw [weightAt,eighth_eq,Fill.reach_eq _ _ (by omega),powerQ_eq,List.length_replicate,wt]

def shift (t z : Word) := add (prod (Nat.bits 8) t) z

noncomputable def shift_machine {a b : Word → Word} (t : PolyComputes a) (z : PolyComputes b) :
    PolyComputes (fun w => shift (a w) (b w)) :=
  NatOps.add (NatOps.mul (const_computes (Nat.bits 8)) t) z

theorem shift_eq (t z : ℕ) : shift t.bits z.bits = (8*t+z).bits := by
  rw [shift,prod_eq,add_eq]
end

/-! A direct finite sum implements both unnormalized coefficients. The zero-length case uses the ordinary empty sum. -/

section
noncomputable def contribution (upper : Bool) (w : Word) :=
  let env := extractPrefix w
  let z := discardPrefix w
  mul (weightAt (items env) z) (factorWord upper (accum env) (shift (context env) z))

noncomputable def contribution_machine (upper : Bool) : PolyComputes (contribution upper) :=
  let e := extractPrefix_computes
  let z := discardPrefix_computes
  let j := shift_machine (after e context_computes) z
  mul_machine (weightAt_machine (after e items_computes) z)
    (factorWord_machine upper (after e accum_computes) j)

noncomputable def coefficient (upper : Bool) (clock t h : Word) :=
  sumOf (contribution upper) (pack clock t h) (indices clock)

noncomputable def coefficient_machine (upper : Bool) {a b d : Word → Word}
    (c : PolyComputes a) (t : PolyComputes b) (h : PolyComputes d) :
    PolyComputes (fun w => coefficient upper (a w) (b w) (d w)) :=
  sumOf_machine (contribution_machine upper) (pack_computes c t h) (after c indices_machine)

theorem range_sum (f : ℕ → ℚ) (D : ℕ) :
    ((List.range D).map f).sum = ∑ z ∈ Finset.range D, f z := by
  induction D with
  | zero => simp
  | succ D ih => simp only [List.range_succ,List.map_append,List.map_singleton,
      List.sum_append,List.sum_singleton,ih,Finset.sum_range_succ]

def massAt (upper : Bool) (D t h : ℕ) := mass D (fun z => factor upper h (8*t+z))

theorem coefficient_eq (upper : Bool) (clock : Word) (t h : ℕ) :
    coefficient upper clock t.bits h.bits = encode (massAt upper clock.length t h) := by
  let f := fun z => wt z * factor upper h (8*t+z)
  have keys : indices clock = listKey Nat.bits (List.range clock.length) := indices_eq clock
  rw [coefficient,keys]
  have ok : ∀ i ∈ List.range clock.length,
      contribution upper (pairBits (pack clock t.bits h.bits,i.bits)) = encode (f i) := by
    intro i hi
    simp only [contribution,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,
      context_pack,accum_pack,weightAt_eq clock i (List.mem_range.mp hi),shift_eq,factorWord_eq,
      mul_eq,f]
  rw [sumOf_eq _ _ f ok,range_sum]
  rfl
end

end Polylog.Exact.ScoreBits
