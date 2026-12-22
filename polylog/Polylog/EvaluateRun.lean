import Polylog.ProfileRun

/-! The score table lists two initial coefficients and all ranks for each vertex in the pool. Repeated rows need no distinguishing key. -/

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
attribute [local irreducible] productOf coefficient factorWord

section
def entry (x y : ℚ) (row : Word) := pack (encode x) (encode y) row

def Profiles {V I : Type} [LinearOrder V] (S : Finset V) (h : I → V → ℕ)
    (x y : V → ℚ) (key : I → Word) (rows : Word) : Prop :=
  ∃ r : V → Word, rows = setKey (fun v => entry (x v) (y v) (r v)) S ∧
    ∀ v ∈ S, Ranks key (fun i => h i v) (r v)

noncomputable def rowCost (w : Word) :=
  let plan := extractPrefix w
  let row := discardPrefix w
  let r := accum row
  difference (sideFactor true (items row) r plan) (sideFactor false (context row) r plan)

noncomputable def rowCost_machine : PolyComputes rowCost :=
  let plan := extractPrefix_computes
  let row := discardPrefix_computes
  let r := after row accum_computes
  difference_machine (sideFactor_machine true (after row items_computes) r plan)
    (sideFactor_machine false (after row context_computes) r plan)

noncomputable def evaluate (clock t state rows : Word) :=
  sumOf rowCost (pack clock t state) rows

noncomputable def evaluate_machine {a b d e : Word → Word} (c : PolyComputes a) (t : PolyComputes b)
    (state : PolyComputes d) (rows : PolyComputes e) :
    PolyComputes (fun w => evaluate (a w) (b w) (d w) (e w)) :=
  sumOf_machine rowCost_machine (pack_computes c t state) rows
end

/-! Sum the exact rational difference over the pool. The fixed prefix can be supplied in reverse order. -/

section
section
variable {V I : Type} {h : I → V → ℕ} {key : I → Word} {row : Word}
    (x y : V → ℚ) (clock : Word) (t : ℕ) (l : List I) (w : List (I × ℕ))

theorem rowCost_eq (v : V) (ok : Ranks key (fun i => h i v) row) :
    rowCost (pairBits (pack clock t.bits (rankState key l w),entry (x v) (y v) row)) =
      encode (column h x bump w v * (l.map fun i => post clock.length t (h i v)).prod -
        column h y below w v * (l.map fun i => pre clock.length t (h i v)).prod) := by
  simp only [rowCost,entry,extractPrefix_pairBits,discardPrefix_pairBits,
    items_pack,context_pack,accum_pack,sideFactor_eq ok,difference_eq]
  rfl
end

variable {V I : Type} [LinearOrder V] {S : Finset V} {h : I → V → ℕ} {x y : V → ℚ}
    {key : I → Word} {rows : Word} (p : Profiles S h x y key rows)
include p

theorem evaluate_eq (clock : Word) (t : ℕ) (l : List I) (w : List (I × ℕ)) :
    evaluate clock t.bits (rankState key l w) rows =
      encode (score S clock.length t h l (column h x bump w) (column h y below w)) := by
  obtain ⟨r,rfl,good⟩ := p
  unfold evaluate sumOf score
  apply QueryBits.sum_walk
  intro v hv
  exact rowCost_eq (h := h) x y clock t l w v (good v hv)

theorem initial_score (clock : Word) (t : ℕ) (l : List I) :
    evaluate clock t.bits (initialRanks (listKey key l)) rows =
      encode (score S clock.length t h l x y) := by
  have eq := evaluate_eq p clock t l []
  rw [column_nil,column_nil] at eq
  exact eq
end

/-! The outer minimization starts with no fixed ranks. A test of a local offset simply adds one pair to the prefix. Both use the same evaluator. -/

section
noncomputable def outerCost (w : Word) :=
  let e := extractPrefix w
  evaluate (items e) (discardPrefix w) (initialRanks (context e)) (accum e)

noncomputable def outerCost_machine : PolyComputes outerCost :=
  let e := extractPrefix_computes
  let init := (after e context_computes).pair (const_computes [])
  evaluate_machine (after e items_computes) discardPrefix_computes init (after e accum_computes)

noncomputable def sweepIndex (clock horizon rows keys : Word) :=
  minimize outerCost (pack clock keys rows) (indices horizon)

noncomputable def sweepIndex_machine {a b d e : Word → Word} (c : PolyComputes a)
    (m : PolyComputes b) (rows : PolyComputes d) (keys : PolyComputes e) :
    PolyComputes (fun w => sweepIndex (a w) (b w) (d w) (e w)) :=
  minimize_machine outerCost_machine (pack_computes c keys rows) (after m indices_machine)

variable {V I : Type} [LinearOrder V] {S : Finset V} {h : I → V → ℕ} {x y : V → ℚ}
    {key : I → Word} {rows : Word} (p : Profiles S h x y key rows)
include p

theorem sweepIndex_eq (clock horizon : Word) (l : List I) :
    sweepIndex clock horizon rows (listKey key l) =
      (best (fun t => score S clock.length t h l x y) horizon.length).bits := by
  have keys : indices horizon = listKey Nat.bits (List.range horizon.length) := indices_eq horizon
  rw [sweepIndex,keys]
  apply minimize_eq
  intro i _
  simp only [outerCost,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,initial_score p]

theorem candidate_eq (clock : Word) (t : ℕ) (l : List I) (w : List (I × ℕ)) (i : I) (z : ℕ) :
    evaluate clock t.bits (rankState key l ((i,8*t+z)::w)) rows =
      encode (fixOne S clock.length t h l (column h x bump w) (column h y below w) i z) := by
  rw [evaluate_eq p,column_cons,column_cons,fixOne]
end

end Polylog.Exact.ScoreBits
