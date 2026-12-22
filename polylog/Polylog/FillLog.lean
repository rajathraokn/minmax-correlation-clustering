import Polylog.FillUnary

namespace Polylog.Exact.Fill
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open BinaryArithmetic

def reach (x : Word) := decide (value (extractPrefix x) ≤ (discardPrefix x).length)

noncomputable def reach_machine : PolyComputes (fun x => [reach x]) := by
  have h := NatOps.le extractPrefix_computes (BitNat.length discardPrefix_computes)
  simpa only [reach,value_bits] using h

theorem reach_eq (n : ℕ) (u : Word) (le : n ≤ u.length) :
    run reach n.bits u = List.replicate n true := by
  refine run_eq (fun a => ?_) u le
  rw [reach,extractPrefix_pairBits,discardPrefix_pairBits,value_bits]

def enough (b : ℕ) (x : Word) := decide (value (extractPrefix x) ≤ b^(discardPrefix x).length)

noncomputable def enough_machine (b : ℕ) : PolyComputes (fun x => [enough b x]) := by
  have h := NatOps.le extractPrefix_computes (BitNat.power (BitNat.literal b) discardPrefix_computes)
  simpa only [enough,value_bits] using h

noncomputable def logWord (b : ℕ) (x : Word) :=
  run (enough b) (UnaryResources.lengthBits x) x

noncomputable def log_machine (b : ℕ) : PolyComputes (logWord b) :=
  run_machine (enough_machine b) UnaryResources.lengthBits_computes id_computes

theorem log_eq {b : ℕ} (hb : 1 < b) (x : Word) :
    logWord b x = List.replicate (Nat.clog b x.length) true := by
  rw [logWord,UnaryResources.lengthBits_eq]
  refine run_eq (fun a => ?_) x ?_
  · simp only [enough,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,
      Nat.clog_le_iff_le_pow hb]
  · exact Nat.clog_le_of_le_pow ((Nat.lt_two_pow_self (n := x.length)).le.trans
      (Nat.pow_le_pow_left hb _))

noncomputable def twiceLog (b : ℕ) (x : Word) := logWord b (x ++ x)

noncomputable def twice_machine (b : ℕ) : PolyComputes (twiceLog b) :=
  let proof := after (id_computes.append id_computes) (log_machine b)
  proof

theorem twice_eq {b : ℕ} (hb : 1 < b) (x : Word) :
    (twiceLog b x).length = Nat.clog b (2*x.length) := by
  rw [twiceLog,log_eq hb,List.length_replicate,List.length_append,two_mul]

end Polylog.Exact.Fill
