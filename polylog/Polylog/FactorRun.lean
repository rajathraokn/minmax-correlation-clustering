import Polylog.SwitchRun

/-! Use the same linear space bound as WordSum for multiplication. Reduction of a rational product never increases either integer height. -/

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

section
theorem product_bits (xs : List ℚ) : NumBits (scalars xs).length xs.prod := by
  induction xs with
  | nil =>
    rw [List.prod_nil]
    exact ⟨by decide,by decide⟩
  | cons x xs ih =>
    rw [List.prod_cons]
    apply ((input_bits x).mul ih).mono
    unfold scalars
    rw [List.map_cons,WordList.encode,WordList.length_cons]
    omega

theorem product_prefix (xs : List ℚ) (n : ℕ) :
    (rational (xs.take n).prod).length ≤ 3*(scalars xs).length+6 := by
  have le : (scalars (xs.take n)).length ≤ (scalars xs).length := by
    rw [scalars,List.map_take,scalars]
    exact WordList.length_encode_take _ _
  exact rational_length ((product_bits _).mono le)

def timesOp : Word → Word := BinaryRational.mulWords ∘ discardPrefix

noncomputable def timesOp_machine : PolyComputes timesOp :=
  discardPrefix_computes.comp BinaryRational.mulWords_computes

theorem fold_times (xs : List ℚ) (a : ℚ) (ctx : Word) :
    (xs.map rational).foldl (WordList.Fold.operation timesOp ctx) (rational a) =
      rational (a*xs.prod) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have op : WordList.Fold.operation timesOp ctx (rational a) (rational x) = rational (a*x) := by
      simp only [WordList.Fold.operation,timesOp,Function.comp_apply,discardPrefix_pairBits,
        rational_eq,BinaryRational.mulWords_pair,mul_comm x a]
    rw [List.map_cons,List.foldl_cons,op,ih,List.prod_cons,mul_assoc]
end

/-! A product and a power of rationals as fixed word programs. The power input supplies the exponent in unary. -/

section
noncomputable def times (x : Word) : Word :=
  WordList.Fold.run timesOp (6*Polynomial.X+8) (pack x [] (rational 1))

noncomputable def times_machine : PolyComputes times :=
  (pack_computes id_computes (const_computes []) (const_computes (rational 1))).comp
    (WordList.Fold.run_computes timesOp_machine (6*Polynomial.X+8))

theorem times_eq (xs : List ℚ) : times (scalars xs) = encode xs.prod := by
  unfold times scalars
  rw [WordList.Fold.run_encode _ _ _ _ _ (3*(scalars xs).length+6)]
  · simpa only [one_mul,rational_eq] using fold_times xs 1 []
  · intro n
    rw [← List.map_take,fold_times,one_mul]
    exact product_prefix xs n
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      WordList.Fold.length_pack,List.length_nil,scalars]
    omega

noncomputable def powerQ (x clock : Word) :=
  times (WordList.repeatWords (pairBits (clock,x)))

noncomputable def powerQ_machine {a b : Word → Word} (x : PolyComputes a) (c : PolyComputes b) :
    PolyComputes (fun w => powerQ (a w) (b w)) :=
  after (after (c.pair x) WordList.repeatWords_computes) times_machine

theorem powerQ_eq (x : ℚ) (clock : Word) : powerQ (encode x) clock = encode (x^clock.length) := by
  have eq : WordList.encode (List.replicate clock.length (encode x)) =
      scalars (List.replicate clock.length x) := by
    rw [scalars,List.map_replicate,rational_eq]
  rw [powerQ,WordList.repeatWords_pair,eq,times_eq,List.prod_replicate]
end

/-! Use the same encoded list for finite products and sums. There is no common denominator or sign test in the interface. -/

section
noncomputable def productOf (f : Word → Word) (env keys : Word) :=
  times (walk f env keys)

noncomputable def productOf_machine {f a b : Word → Word} (m : PolyComputes f)
    (env : PolyComputes a) (keys : PolyComputes b) :
    PolyComputes (fun w => productOf f (a w) (b w)) :=
  after (walk_machine m env keys) times_machine

noncomputable def sumOf (f : Word → Word) (env keys : Word) :=
  sumWords (walk f env keys)

noncomputable def sumOf_machine {f a b : Word → Word} (m : PolyComputes f)
    (env : PolyComputes a) (keys : PolyComputes b) :
    PolyComputes (fun w => sumOf f (a w) (b w)) :=
  after (walk_machine m env keys) sum_machine

section
variable {A : Type} {f : Word → Word} {env : Word}
    (c : A → Word) (l : List A) (v : A → ℚ)
    (ok : ∀ i ∈ l, f (pairBits (env,c i)) = encode (v i))
include ok

theorem scalar_walk :
    walk f env (listKey c l) = scalars (l.map v) := by
  rw [scalars,List.map_map]
  refine walk_eq l c (rational ∘ v) ?_
  intro i hi
  rw [ok i hi,Function.comp_apply,rational_eq]

theorem productOf_eq :
    productOf f env (listKey c l) = encode (l.map v).prod := by
  rw [productOf,scalar_walk c l v ok,times_eq]

theorem sumOf_eq :
    sumOf f env (listKey c l) = encode (l.map v).sum := by
  rw [sumOf,scalar_walk c l v ok,sum_correct,rational_eq]
end

def difference (a b : Word) := Fund.Packed.Numeric.sub (pairBits (a,b))

noncomputable def difference_machine {a b : Word → Word} (m : PolyComputes a)
    (n : PolyComputes b) : PolyComputes (fun w => difference (a w) (b w)) :=
  after (m.pair n) Fund.Packed.Numeric.sub_machine

theorem difference_eq (x y : ℚ) :
    difference (encode x) (encode y) = encode (x-y) :=
  Fund.Packed.Numeric.sub_correct (x,y)
end

end Polylog.Exact.ScoreBits
