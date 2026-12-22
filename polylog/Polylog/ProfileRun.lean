import Polylog.OffsetSum

/-! An index can be looked up in the precomputed rank row by its code. The semantic contract only asks for correct answers on actual indices. -/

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
noncomputable def findRank (row i : Word) := discardPrefix (fetch i row)

noncomputable def findRank_machine {a b : Word → Word} (r : PolyComputes a) (i : PolyComputes b) :
    PolyComputes (fun w => findRank (a w) (b w)) :=
  second (fetch_machine i r)

def Ranks {I : Type} (key : I → Word) (h : I → ℕ) (row : Word) :=
  ∀ i, findRank row (key i) = (h i).bits

def rankRows {I : Type} (key : I → Word) (h : I → ℕ) (l : List I) :=
  listKey (fun i => pairBits (key i,(h i).bits)) l

theorem rankRows_ok {I : Type} {key : I → Word} (inj : Function.Injective key)
    (h : I → ℕ) (l : List I) (all : ∀ i, i ∈ l) : Ranks key h (rankRows key h l) := by
  intro i
  let src := fun j => pairBits (key j,(h j).bits)
  have read := fetch_eq src key inj (fun j => extractPrefix_pairBits _ _) (all i)
  change discardPrefix (fetch (key i) (listKey src l)) = _
  rw [read]
  exact discardPrefix_pairBits _ _

noncomputable def fixedTerm (upper : Bool) (w : Word) :=
  let p := discardPrefix w
  factorWord upper (findRank (extractPrefix w) (extractPrefix p)) (discardPrefix p)

noncomputable def fixedTerm_machine (upper : Bool) : PolyComputes (fixedTerm upper) :=
  let i := first discardPrefix_computes
  factorWord_machine upper (findRank_machine extractPrefix_computes i) (second discardPrefix_computes)

noncomputable def futureTerm (upper : Bool) (w : Word) :=
  let e := extractPrefix w
  coefficient upper (items e) (context e) (findRank (accum e) (discardPrefix w))

noncomputable def futureTerm_machine (upper : Bool) : PolyComputes (futureTerm upper) :=
  let e := extractPrefix_computes
  let h := findRank_machine (after e accum_computes) discardPrefix_computes
  coefficient_machine upper (after e items_computes) (after e context_computes) h
end

/-! The scored product separates the fixed decisions from the remaining keys. Only the latter need a sum over random offsets. -/

section
variable {I : Type} {key : I → Word} {h : I → ℕ} {row : Word}
    (ok : Ranks key h row) (upper : Bool)
include ok

theorem fixed_eq (w : List (I × ℕ)) :
    productOf (fixedTerm upper) row (listKey (duo key Nat.bits) w) =
      encode (w.map fun p => factor upper (h p.1) p.2).prod := by
  apply productOf_eq
  rintro ⟨i,j⟩ _
  simp only [fixedTerm,duo,extractPrefix_pairBits,discardPrefix_pairBits,ok i,factorWord_eq]

theorem future_eq (clock : Word) (t : ℕ) (l : List I) :
    productOf (futureTerm upper) (pack clock t.bits row) (listKey key l) =
      encode (l.map fun i => massAt upper clock.length t (h i)).prod := by
  apply productOf_eq
  intro i _
  simp only [futureTerm,extractPrefix_pairBits,discardPrefix_pairBits,
    items_pack,context_pack,accum_pack,ok i,coefficient_eq]
end

/-! One program handles both signs of each summand, with parameters for the clock, sweep index, remaining keys and chosen ranks. -/

section
noncomputable def sideFactor (upper : Bool) (weight row plan : Word) :=
  let state := accum plan
  let past := productOf (fixedTerm upper) row (discardPrefix state)
  let env := pack (items plan) (context plan) row
  let rest := productOf (futureTerm upper) env (extractPrefix state)
  mul (mul weight past) rest

noncomputable def sideFactor_machine (upper : Bool) {a b d : Word → Word}
    (weight : PolyComputes a) (row : PolyComputes b) (plan : PolyComputes d) :
    PolyComputes (fun w => sideFactor upper (a w) (b w) (d w)) :=
  let state := after plan accum_computes
  let past := productOf_machine (fixedTerm_machine upper) row (second state)
  let env := pack_computes (after plan items_computes) (after plan context_computes) row
  let rest := productOf_machine (futureTerm_machine upper) env (first state)
  mul_machine (mul_machine weight past) rest

theorem sideFactor_eq {I : Type} {key : I → Word} {h : I → ℕ} {row : Word}
    (ok : Ranks key h row) (upper : Bool) (x : ℚ) (clock : Word) (t : ℕ)
    (l : List I) (w : List (I × ℕ)) :
    sideFactor upper (encode x) row (pack clock t.bits (rankState key l w)) =
      encode (x * (w.map fun p => factor upper (h p.1) p.2).prod *
        (l.map fun i => massAt upper clock.length t (h i)).prod) := by
  simp only [sideFactor,rankState,items_pack,context_pack,accum_pack,extractPrefix_pairBits,
    discardPrefix_pairBits,fixed_eq ok,future_eq ok,mul_eq]
end

end Polylog.Exact.ScoreBits
