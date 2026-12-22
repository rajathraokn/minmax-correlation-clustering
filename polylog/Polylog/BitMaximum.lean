import Polylog.BuildNat

/-! A maximum is always one of zero and the entries read so far.
The same input length therefore bounds every partial accumulator. -/
namespace Polylog.Exact.Maximum
open OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open WordList.Fold BinaryArithmetic

def choose (x : Word) :=
  if decide (value (context x) ≤ value (accum x)) then accum x else context x

noncomputable def choose_machine : PolyComputes choose :=
  (NatOps.le context_computes accum_computes).cond accum_computes context_computes

theorem choose_eq (n a : ℕ) :
    operation choose [] a.bits n.bits = (max a n).bits := by
  change choose (pack [] n.bits a.bits) = _
  rw [choose,context_pack,accum_pack,value_bits,value_bits]
  by_cases le : n ≤ a
  · simp [le]
  · simp [le,max_eq_right (le_of_not_ge le)]

theorem folded (xs : List ℕ) (a : ℕ) :
    (xs.map Nat.bits).foldl (operation choose []) a.bits = (xs.foldl max a).bits := by
  induction xs generalizing a with
  | nil => rfl
  | cons n xs ih => rw [List.map_cons,List.foldl_cons,choose_eq,ih,List.foldl_cons]

theorem fold_le (xs : List ℕ) (a b : ℕ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ z ∈ xs, z ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons n xs ih =>
    rw [List.foldl_cons,ih,max_le_iff,List.forall_mem_cons,and_assoc]

def high (xs : List ℕ) := xs.foldl max 0

theorem high_le (xs : List ℕ) (b : ℕ) :
    high xs ≤ b ↔ ∀ z ∈ xs, z ≤ b := by
  simp only [high,fold_le,Nat.zero_le,true_and]

theorem fold_length (xs : List ℕ) :
    (high xs).bits.length ≤ (NaturalArray.encode xs).length := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  apply lt_of_le_of_lt (b := 2^(NaturalArray.encode xs).length-1)
  · apply (high_le _ _).mpr
    intro z hz
    have le : z.size ≤ (NaturalArray.encode xs).length := by
      rw [← Nat.size_eq_bits_len]
      exact WordList.length_member_le_encode (List.mem_map_of_mem (f := Nat.bits) hz)
    exact Nat.le_sub_one_of_lt (Nat.size_le.mp le)
  · exact Nat.sub_lt (by positivity) (by decide)

noncomputable def maxWord (w : Word) :=
  WordList.Fold.run choose (3*Polynomial.X+2) (pack w [] [])

noncomputable def max_machine : PolyComputes maxWord :=
  (pack_computes id_computes (const_computes []) (const_computes [])).comp
    (WordList.Fold.run_computes choose_machine (3*Polynomial.X+2))

theorem max_eq (xs : List ℕ) : maxWord (NaturalArray.encode xs) = (high xs).bits := by
  rw [maxWord,NaturalArray.encode,WordList.Fold.run_encode _ _ _ _ _ (NaturalArray.encode xs).length]
  · exact folded xs 0
  · intro j
    rw [← List.map_take]
    change (((xs.take j).map Nat.bits).foldl (operation choose []) (Nat.bits 0)).length ≤ _
    rw [folded]
    apply (fold_length _).trans
    simp only [NaturalArray.encode,List.map_take]
    exact WordList.length_encode_take _ _
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
      length_pack,List.length_nil,NaturalArray.encode]
    omega

end Polylog.Exact.Maximum
