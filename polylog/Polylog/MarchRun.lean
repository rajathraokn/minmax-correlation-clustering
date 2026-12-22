import Polylog.MinimumRun

/-! Recompute the two factors from the reverse prefix of chosen ranks. No running product or rational accumulator has to survive a decision. -/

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
section
variable {V I : Type} (S : Finset V) (D t : ℕ) (h : I → V → ℕ) (x y : V → ℚ)

def column (factor : ℕ → ℕ → ℚ) (w : List (I × ℕ)) (v : V) :=
  x v * (w.map fun p => factor (h p.1 v) p.2).prod

theorem column_cons (factor : ℕ → ℕ → ℚ) (w : List (I × ℕ)) (i : I) (j : ℕ) :
    column h x factor ((i,j)::w) = fun v => column h x factor w v * factor (h i v) j := by
  funext v
  simp only [column,List.map_cons,List.prod_cons]
  ring

theorem column_nil (factor : ℕ → ℕ → ℚ) : column h x factor [] = x := by
  funext v
  simp [column]

def decision (l : List I) (w : List (I × ℕ)) (i : I) :=
  8*t + best (fixOne S D t h l (column h x bump w) (column h y below w) i) D

def choices (l : List I) (w : List (I × ℕ)) :=
  chooseRanks S D t h l (column h x bump w) (column h y below w)

theorem choices_cons (i : I) (l : List I) (w : List (I × ℕ)) :
    choices S D t h x y (i::l) w =
      let a := (i,decision S D t h x y l w i)
      a :: choices S D t h x y l (a::w) := by
  simp only [choices,chooseRanks,decision,column_cons]
end

def rankState {I : Type} (key : I → Word) (l : List I) (w : List (I × ℕ)) :=
  pairBits (listKey key l,listKey (duo key Nat.bits) w)

def rankInput (env i tail prior : Word) := pack env i (pairBits (tail,prior))

def chooseRank (select : Word → Word) (w : Word) :=
  let env := items w
  let i := context w
  let tail := WordList.tail (extractPrefix (accum w))
  let prior := discardPrefix (accum w)
  let j := select (rankInput env i tail prior)
  pairBits (tail,WordList.cons (pairBits (i,j)) prior)

noncomputable def chooseRank_machine {select : Word → Word} (m : PolyComputes select) :
    PolyComputes (chooseRank select) :=
  let tail := after (first accum_computes) WordList.tail_computes
  let prior := second accum_computes
  let j := after (pack_computes items_computes context_computes (tail.pair prior)) m
  tail.pair (WordList.cons_computes (context_computes.pair j) prior)
end

/-! The clock gives the next key. The state already contains the suffix, so a single tail operation exposes all future keys. -/

section
def Selects {V I : Type} (S : Finset V) (D t : ℕ) (h : I → V → ℕ) (x y : V → ℚ)
    (key : I → Word) (env : Word) (select : Word → Word) :=
  ∀ (i : I) (l : List I) (w : List (I × ℕ)),
    select (rankInput env (key i) (listKey key l) (listKey (duo key Nat.bits) w)) =
      (decision S D t h x y l w i).bits

variable {V I : Type} {S : Finset V} {D t : ℕ} {h : I → V → ℕ} {x y : V → ℚ}
    {key : I → Word} {env : Word} {select : Word → Word}
    (ok : Selects S D t h x y key env select)
include ok

theorem chooseRank_eq (i : I) (l : List I) (w : List (I × ℕ)) :
    operation (chooseRank select) env (rankState key (i::l) w) (key i) =
      rankState key l ((i,decision S D t h x y l w i)::w) := by
  change chooseRank select (pack env (key i) (rankState key (i::l) w)) = _
  have tail : WordList.tail (listKey key (i::l)) = listKey key l := by
    rw [listKey,List.map_cons,WordList.encode,WordList.tail_cons]
    rfl
  simp only [chooseRank,items_pack,context_pack,accum_pack,rankState,extractPrefix_pairBits,
    discardPrefix_pairBits,tail,ok i l w]
  rfl

theorem partial_choices (l : List I) (w : List (I × ℕ)) (n : ℕ) :
    ((l.map key).take n).foldl (operation (chooseRank select) env) (rankState key l w) =
      rankState key (l.drop n) (((choices S D t h x y l w).take n).reverse ++ w) := by
  induction n generalizing l w with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp [choices,chooseRanks]
    | cons i l =>
      simp only [List.map_cons,List.take_succ_cons,List.foldl_cons,chooseRank_eq ok,ih,
        List.drop_succ_cons,choices_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
end

/-! The state after every prefix contains the actual answers in reverse order. No score bound or success hypothesis is needed. -/

section
variable {V I : Type} {S : Finset V} {D t : ℕ} {h : I → V → ℕ} {x y : V → ℚ}
    {key : I → Word} {env : Word} {select : Word → Word}

theorem ranks_prefix (ok : Selects S D t h x y key env select) (l : List I) (n : ℕ) :
    ((l.map key).take n).foldl (operation (chooseRank select) env) (rankState key l []) =
      rankState key (l.drop n) (((chooseRanks S D t h l x y).take n).reverse) := by
  rw [partial_choices ok,choices,column_nil,column_nil,List.append_nil]

theorem rank_keys (S : Finset V) (D t : ℕ) (h : I → V → ℕ) (l : List I) (x y : V → ℚ) :
    (chooseRanks S D t h l x y).map Prod.fst = l := by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih => simp only [chooseRanks,List.map_cons,ih]

theorem rank_bound {l : List I} {p : I × ℕ} (mem : p ∈ chooseRanks S D t h l x y) :
    p.2 ≤ 8*t + D := by
  induction l generalizing x y with
  | nil => simp [chooseRanks] at mem
  | cons i l ih =>
    rw [chooseRanks] at mem
    rcases List.mem_cons.mp mem with rfl|more
    · dsimp only
      apply Nat.add_le_add_left
      cases D with
      | zero => exact le_rfl
      | succ D => exact (best_lt _ (Nat.succ_pos D)).le
    · exact ih more

theorem ranks_fold (ok : Selects S D t h x y key env select) (l : List I) :
    (l.map key).foldl (operation (chooseRank select) env) (rankState key l []) =
      rankState key [] (chooseRanks S D t h l x y).reverse := by
  have size := congrArg List.length (rank_keys S D t h l x y)
  rw [List.length_map] at size
  have eq := ranks_prefix ok l l.length
  rw [List.take_of_length_le (List.length_map (as := l) key).le,List.drop_length,
    List.take_of_length_le size.le] at eq
  exact eq
end

end Polylog.Exact.ScoreBits
