import Polylog.WindowRun

/-! Derive both binary counts directly from the number of vertices. The logarithm base is fixed before the input. -/

namespace Polylog.Exact.SlotBits
open Compile Work Fund Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open BinaryArithmetic (value_bits)
open Fill (twice_machine twice_eq log_machine log_eq)

section
noncomputable def minus {f g : Word → ℕ} (a : BitNat.Computes f) (b : BitNat.Computes g) :
    BitNat.Computes (fun x => f x - g x) := by
  simpa only [value_bits] using NatOps.sub a b

noncomputable def slots (b : ℕ) (hb : 0 < b) :
    BitNat.Computes (fun x => (chooseScale x.length b).P) := by
  have two : 1 < 2^b := one_lt_pow₀ (by decide) hb.ne'
  let l := twice_machine 2
  let j := after l (twice_machine (2^b))
  let r := BitNat.power (BitNat.literal 2) j
  let m := BitNat.times (BitNat.times (BitNat.literal 400) (BitNat.length l)) r
  simpa only [BitNat.Computes,twice_eq two,twice_eq (by decide : 1 < 2),chooseScale,Scale.P,
    Scale.R,Scale.J,Graph.level] using m

noncomputable def pad (b : ℕ) :
    BitNat.Computes (fun x => (chooseScale x.length b).H) := by
  let h := after (Compile.prepend true (twice_machine 2)) (log_machine 2)
  let m := BitNat.power (BitNat.literal 2) h
  simpa only [BitNat.Computes,log_eq (by decide : 1 < 2),List.length_replicate,List.length_cons,
    twice_eq (by decide : 1 < 2),chooseScale,Scale.H,Scale.h,Graph.level] using m

noncomputable def count (b : ℕ) (hb : 0 < b) :
    BitNat.Computes (fun x => (chooseScale x.length b).P - 8*(chooseScale x.length b).H) :=
  minus (slots b hb) (BitNat.times (BitNat.literal 8) (pad b))
end

/-! Even if the machine receives arbitrary words the loop length has a fixed quadratic cap. For the empty graph the number of slots is zero. -/

section
noncomputable def envelope : Polynomial ℕ := 6400*Polynomial.X^2

theorem limit (b : ℕ) (hb : 0 < b) (n : ℕ) :
    (chooseScale n b).P ≤ envelope.eval n := by
  rw [envelope,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X]
  by_cases hn : 0 < n
  · let A := chooseScale n b
    have le : A.L ≤ 2*n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have r : A.R ≤ 4*(2*n) := (choose_valid hn hb).reserve.trans (Nat.mul_le_mul_left 4 le)
    calc
      A.P ≤ 400*(2*n)*(4*(2*n)) := Nat.mul_le_mul (Nat.mul_le_mul_left 400 le) r
      _ = 6400*n^2 := by ring
  · have eq : n = 0 := by omega
    simp [eq,chooseScale,Scale.P,Graph.level]

noncomputable def write {f : Word → ℕ} (m : BitNat.Computes f)
    (bound : ∀ w, f w ≤ envelope.eval w.length) :
    PolyComputes (fun w => List.replicate (f w) true) := by
  let extra := PolynomialCounter.choose envelope
  have e : (fun w => Fill.run Fill.reach (f w).bits (extra.word w)) =
      (fun w => List.replicate (f w) true) := by
    funext w
    exact Fill.reach_eq _ _ (by rw [PolynomialCounter.word_length]; exact bound w)
  rw [← e]
  exact Fill.run_machine Fill.reach_machine m extra.computes
end

/-! The graph supplies the unary number of strips, the binary padding factor, and the complete ordered list of ticket ranks. -/

section
noncomputable def gain (b : ℕ) (hb : 0 < b) :
    PolyComputes (fun x => List.replicate (chooseScale x.length b).P true) :=
  write (slots b hb) (fun x => limit b hb x.length)

noncomputable def blocks (b : ℕ) (hb : 0 < b) :
    PolyComputes (fun x =>
      List.replicate ((chooseScale x.length b).P-8*(chooseScale x.length b).H) true) :=
  write (count b hb) (fun x => (Nat.sub_le ..).trans (limit b hb x.length))

noncomputable def bundle (A : Scale) :=
  pack (List.replicate A.P true) A.H.bits (listKey Nat.bits (List.range (A.P-8*A.H)))

noncomputable def bundle_machine (b : ℕ) (hb : 0 < b) :
    PolyComputes (fun x => bundle (chooseScale x.length b)) := by
  let m := pack_computes (gain b hb) (pad b) (after (blocks b hb) indices_machine)
  simpa only [bundle,listKey,indices_eq,List.length_replicate] using m

noncomputable def fromGraph (b : ℕ) (w : Word) :=
  bundle (chooseScale (Unary.count (vertices w)).length b)

noncomputable def fromGraph_machine (b : ℕ) (hb : 0 < b) : PolyComputes (fromGraph b) :=
  let m := after (after vertices_machine Unary.count_machine) (bundle_machine b hb)
  m

theorem fromGraph_eq {V : Type} [LinearOrder V] (c : V → Word) (G : Graph V)
    [DecidableRel G.hard] (b : ℕ) :
    fromGraph b (graph c G) = bundle (chooseScale G.verts.card b) := by
  rw [fromGraph,vertices_eq,setKey,listKey,Unary.count_eq,List.length_replicate,
    List.length_map,Finset.length_sort]
end

end Polylog.Exact.SlotBits
