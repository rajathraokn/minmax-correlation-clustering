import Polylog.IndexKey

/-! Transform only the block prefix of a variable key. The natural
pairing function is evaluated by one comparison and binary arithmetic. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open BinaryArithmetic

def address (k i : Word) :=
  if decide (value i ≤ value k) then
    (value k * value k + value k + value i + 2).bits
  else (value i * value i + value k + 2).bits

noncomputable def address_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => address (f x) (g x)) := by
  let k := BitNat.readBits a
  let i := BitNat.readBits b
  let left := BitNat.plus (BitNat.plus (BitNat.times k k) k) i
  let right := BitNat.plus (BitNat.times i i) k
  exact (NatOps.le b a).cond (BitNat.plus left (BitNat.literal 2))
    (BitNat.plus right (BitNat.literal 2))

theorem address_eq (k i : ℕ) : address k.bits i.bits = (slot k i).bits := by
  rw [address,value_bits,value_bits,slot,Nat.pair]
  by_cases h : i ≤ k
  · simp [h,Nat.not_lt.mpr h]
  · simp [h,Nat.lt_of_not_ge h]

def relocate (k v : Word) :=
  pairBits (address k (extractPrefix v),discardPrefix v)

noncomputable def relocate_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => relocate (f x) (g x)) :=
  (address_machine a (first b)).pair (second b)

theorem relocate_eq {V : Type} (c : V → Word) (k : ℕ) (v : Var V) :
    relocate k.bits (varKey c v) = varKey c (v.move (slot k)) := by
  cases v <;> simp only [relocate,varKey,Var.move,extractPrefix_pairBits,
    discardPrefix_pairBits,address_eq]

end Polylog.Exact.JointBits
