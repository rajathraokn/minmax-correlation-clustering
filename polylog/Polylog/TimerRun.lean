import Polylog.RankingRun

/-! The same strip budget suffices for both sweep clocks, even at level zero. Its positivity is only needed for a nonempty ledger. -/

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
open Shared.LP
open ScaleInput (node)
open LabelBits (book vector Capped)
open Tally (Below)
open BinaryRational (natWords natWords_computes natWords_bits)
open EpochBits (ratio ratio_machine ratio_eq)

section
theorem sweep_clocks (A : Scale) : 128*A.L ≤ A.P ∧ 32*A.R*A.L ≤ A.P := by
  have hr : 0 < A.R := by unfold Scale.R; positivity
  have hl := Nat.le_mul_of_pos_right A.L hr
  unfold Scale.P
  constructor <;> nlinarith only [hl,Nat.zero_le A.L]

theorem ledger_clocks {A : Scale} (ok : A.Valid) :
    A.L ≤ A.P ∧ A.R*(A.L+1) ≤ A.P := by
  have hr : 0 < A.R := by unfold Scale.R; positivity
  have hl := Nat.le_mul_of_pos_right A.L hr
  have hd := Nat.le_mul_of_pos_left A.R ok.hl
  unfold Scale.P
  constructor <;> nlinarith only [hl,hd,hr]

noncomputable def levels (b : ℕ) :
    BitNat.Computes (fun x => (chooseScale x.length b).L) := by
  let m := BitNat.length (Fill.twice_machine 2)
  simpa only [BitNat.Computes,Fill.twice_eq (by decide : 1 < 2),
    chooseScale,Graph.level] using m

noncomputable def reserve (b : ℕ) (hb : 0 < b) :
    BitNat.Computes (fun x => (chooseScale x.length b).R) := by
  have two : 1 < 2^b := one_lt_pow₀ (by decide) hb.ne'
  let j := after (Fill.twice_machine 2) (Fill.twice_machine (2^b))
  let r := BitNat.power (BitNat.literal 2) j
  simpa only [BitNat.Computes,Fill.twice_eq two,Fill.twice_eq (by decide : 1 < 2),
    chooseScale,Scale.R,Scale.J,Graph.level] using r
end

/-! Compute the rational discount using the binary reserve. Neither loop clock depends on the rational edge weights. -/

section
def rateWord (r : Word) := ratio (encode 1) (scale 16 (natWords r))

noncomputable def rateWord_machine : PolyComputes rateWord :=
  ratio_machine (const_computes _) (scale_machine 16 natWords_computes)

theorem rateWord_eq (r : ℕ) : rateWord r.bits = encode (discount r) := by
  rw [rateWord,natWords_bits,scale_eq,EpochBits.ratio_eq,discount]

def timing (A : Scale) :=
  pack (List.replicate A.P true) (encode (discount A.R))
    (pairBits (List.replicate (128*A.L) true,List.replicate (32*A.R*A.L) true))

noncomputable def timing_machine (b : ℕ) (hb : 0 < b) :
    PolyComputes (fun x => timing (chooseScale x.length b)) := by
  let l := levels b
  let r := reserve b hb
  let d := SlotBits.write (BitNat.times (BitNat.literal 128) l)
    (fun x => (sweep_clocks _).1.trans (SlotBits.limit b hb x.length))
  let m := SlotBits.write (BitNat.times (BitNat.times (BitNat.literal 32) r) l)
    (fun x => (sweep_clocks _).2.trans (SlotBits.limit b hb x.length))
  let q := after r rateWord_machine
  let result := pack_computes (SlotBits.gain b hb) q (d.pair m)
  simpa only [timing,rateWord_eq] using result
end

/-! The timing data are uniform in the graph word. The exponent parameter is fixed before the input. -/

section
noncomputable def timer (b : ℕ) (g : Word) := timing (chooseScale (Unary.count (vertices g)).length b)

noncomputable def timer_machine (b : ℕ) (hb : 0 < b) : PolyComputes (timer b) :=
  let m := after (after vertices_machine Unary.count_machine) (timing_machine b hb)
  m

theorem timer_eq {V : Type} [LinearOrder V] (c : V → Word) (G : Graph V)
    [DecidableRel G.hard] (b : ℕ) :
    timer b (graph c G) = timing (chooseScale G.verts.card b) := by
  rw [timer,vertices_eq,setKey,listKey,Unary.count_eq,List.length_replicate,
    List.length_map,Finset.length_sort]
end

end Polylog.Exact.ScoreBits
