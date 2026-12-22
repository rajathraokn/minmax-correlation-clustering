import Polylog.EvaluateRun

/-! The input keeps the two unary clocks next to the read-only score table. Test each offset by temporarily prepending it to the decided ranks. -/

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
def rankEnv (clock horizon rows t : Word) := pack clock horizon (pairBits (rows,t))

noncomputable def rankEnv_machine {a b d e : Word → Word} (c : PolyComputes a)
    (m : PolyComputes b) (rows : PolyComputes d) (t : PolyComputes e) :
    PolyComputes (fun w => rankEnv (a w) (b w) (d w) (e w)) :=
  pack_computes c m (rows.pair t)

def tentative (state i j : Word) :=
  pairBits (extractPrefix state,WordList.cons (pairBits (i,j)) (discardPrefix state))

noncomputable def tentative_machine {a b d : Word → Word} (s : PolyComputes a)
    (i : PolyComputes b) (j : PolyComputes d) :
    PolyComputes (fun w => tentative (a w) (b w) (d w)) :=
  (first s).pair (WordList.cons_computes (i.pair j) (second s))

theorem tentative_eq {I : Type} (key : I → Word) (l : List I) (w : List (I × ℕ)) (i : I) (j : ℕ) :
    tentative (rankState key l w) (key i) j.bits = rankState key l ((i,j)::w) := by
  rw [tentative,rankState,extractPrefix_pairBits,discardPrefix_pairBits]
  rfl

noncomputable def testOffset (w : Word) :=
  let step := extractPrefix w
  let env := items step
  let t := discardPrefix (accum env)
  let new := tentative (accum step) (context step) (shift t (discardPrefix w))
  evaluate (items env) t new (extractPrefix (accum env))

noncomputable def testOffset_machine : PolyComputes testOffset :=
  let step := extractPrefix_computes
  let env := after step items_computes
  let data := after env accum_computes
  let t := second data
  let new := tentative_machine (after step accum_computes) (after step context_computes)
    (shift_machine t discardPrefix_computes)
  evaluate_machine (after env items_computes) t new (first data)
end

/-! An offset is minimized with the same comparison program as the sweep. The original recursive step therefore satisfies the prefix fold interface. -/

section
noncomputable def decideRank (w : Word) :=
  let env := items w
  shift (discardPrefix (accum env)) (minimize testOffset w (indices (items env)))

noncomputable def decideRank_machine : PolyComputes decideRank :=
  let z := minimize_machine testOffset_machine id_computes
    (after (after items_computes items_computes) indices_machine)
  shift_machine (second (after items_computes accum_computes)) z

variable {V I : Type} [LinearOrder V] {S : Finset V} {h : I → V → ℕ} {x y : V → ℚ}
    {key : I → Word} {rows : Word} (p : Profiles S h x y key rows)
include p

theorem testOffset_eq (clock horizon : Word) (t : ℕ) (i : I) (l : List I)
    (w : List (I × ℕ)) (z : ℕ) :
    testOffset (pairBits (rankInput (rankEnv clock horizon rows t.bits) (key i)
      (listKey key l) (listKey (duo key Nat.bits) w),z.bits)) =
      encode (fixOne S clock.length t h l (column h x bump w) (column h y below w) i z) := by
  simp only [testOffset,rankInput,rankEnv,extractPrefix_pairBits,discardPrefix_pairBits,
    items_pack,context_pack,accum_pack,shift_eq]
  change evaluate clock t.bits (tentative (rankState key l w) (key i) (8*t+z).bits) rows = _
  rw [tentative_eq,candidate_eq p]

theorem selects (clock horizon : Word) (t : ℕ) :
    Selects S clock.length t h x y key (rankEnv clock horizon rows t.bits) decideRank := by
  intro i l w
  let f := fixOne S clock.length t h l (column h x bump w) (column h y below w) i
  let e := rankInput (rankEnv clock horizon rows t.bits) (key i)
    (listKey key l) (listKey (duo key Nat.bits) w)
  have offset : minimize testOffset e (indices clock) = (best f clock.length).bits := by
    have ids : indices clock = listKey Nat.bits (List.range clock.length) := indices_eq clock
    rw [ids]
    exact minimize_eq f clock.length (fun z _ => testOffset_eq p clock horizon t i l w z)
  have a : items (items e) = clock := by simp only [e,rankInput,rankEnv,items_pack]
  have b : discardPrefix (accum (items e)) = t.bits := by
    simp only [e,rankInput,rankEnv,items_pack,accum_pack,discardPrefix_pairBits]
  change decideRank e = _
  dsimp only [decideRank]
  rw [a,b,offset,shift_eq]
  rfl
end

/-! A fixed polynomial bit program for the entire rank selection on a supplied score table. Neither minimization needs a precondition excluding an empty list. -/

section
noncomputable def chooseList (clock horizon rows keys : Word) :=
  let t := sweepIndex clock horizon rows keys
  rankList decideRank (rankEnv clock horizon rows t) keys

noncomputable def chooseList_machine {a b d e : Word → Word} (c : PolyComputes a)
    (m : PolyComputes b) (rows : PolyComputes d) (keys : PolyComputes e) :
    PolyComputes (fun w => chooseList (a w) (b w) (d w) (e w)) :=
  let t := sweepIndex_machine c m rows keys
  rankList_machine decideRank_machine (rankEnv_machine c m rows t) keys

theorem room (clock horizon rows : Word) (f : ℕ → ℚ) :
    let t := best f horizon.length
    8*t+clock.length ≤ 9*(rankEnv clock horizon rows t.bits).length := by
  have fit : best f horizon.length ≤ horizon.length := by
    cases n : horizon.length with
    | zero => exact le_rfl
    | succ k => exact (best_lt f (Nat.succ_pos k)).le
  dsimp only [rankEnv]
  rw [length_pack]
  omega

variable {V I : Type} [LinearOrder V] {S : Finset V} {h : I → V → ℕ} {x y : V → ℚ}
    {key : I → Word} {rows : Word} (p : Profiles S h x y key rows)

include p in
theorem chooseList_eq (clock horizon : Word) (l : List I) :
    chooseList clock horizon rows (listKey key l) =
      let t := best (fun t => score S clock.length t h l x y) horizon.length
      listKey (duo key Nat.bits) (chooseRanks S clock.length t h l x y) := by
  dsimp only [chooseList]
  rw [sweepIndex_eq p]
  exact rankList_eq (selects p clock horizon _) l (room clock horizon rows _)

theorem sweep_eq (clock horizon : Word) (l : List I) (rate : ℚ)
    (table : Profiles S h x (fun v => (1+rate)*x v) key rows) :
    chooseList clock horizon rows (listKey key l) =
      listKey (duo key Nat.bits) (sweep S clock.length h l x rate horizon.length) :=
  chooseList_eq table clock horizon l
end

end Polylog.Exact.ScoreBits
