import Polylog.BitScan
import Mathlib.Data.List.Induction

/-! One bit per proposed restriction. A proposal always appends true
to the *accepted/rejected* history. A rejected proposal appends false
instead, so all later positions keep their original indices. -/
namespace Polylog.Exact.Votes
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

def code (bs : List Bool) := WordList.encode (bs.map fun b => [b])

theorem code_length (bs : List Bool) : (code bs).length = 4*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold code at *
    rw [List.map_cons,WordList.encode,WordList.length_cons,List.length_cons,List.length_nil,
      List.length_cons,ih]
    omega

theorem code_snoc (bs : List Bool) (b : Bool) :
    code (bs++[b]) = code bs ++ WordList.cons [b] [] := by
  rw [code,List.map_append,WordList.encode_append]
  rfl

variable (ask : Word → Bool) (ctx : Word)

def test (bs : List Bool) := ask (pairBits (ctx,code bs))

def history : ℕ → List Bool
  | 0 => []
  | n+1 =>
    let bs := history n
    bs ++ [test ask ctx (bs++[true])]

theorem history_length (n : ℕ) : (history ask ctx n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [history,List.length_append,List.length_cons,List.length_nil,ih]

def prior (x : Word) := discardPrefix (discardPrefix x)
def proposed (x : Word) := pairBits (extractPrefix x,prior x ++ WordList.cons [true] [])
def step (x : Word) := prior x ++ WordList.cons [ask (proposed x)] []

noncomputable def proposed_machine : PolyComputes proposed :=
  extractPrefix_computes.pair ((discardPrefix_computes.comp discardPrefix_computes).append
    (const_computes (WordList.cons [true] [])))

noncomputable def step_machine (machine : PolyComputes (fun x => [ask x])) :
    PolyComputes (step ask) :=
  (discardPrefix_computes.comp discardPrefix_computes).append
    (WordList.cons_computes (proposed_machine.comp machine) (const_computes []))

theorem step_eq (bs : List Bool) (w : Word) :
    WordList.Fold.operation (step ask) ctx (code bs) w =
      code (bs ++ [test ask ctx (bs++[true])]) := by
  simp only [WordList.Fold.operation,step,proposed,prior,extractPrefix_pairBits,
    discardPrefix_pairBits,test,code_snoc]

theorem folded (xs : List Word) :
    xs.foldl (WordList.Fold.operation (step ask) ctx) [] = code (history ask ctx xs.length) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys w ih =>
    rw [List.foldl_append,ih,List.foldl_cons,List.foldl_nil,step_eq,List.length_append,
      List.length_cons,List.length_nil,history]

end Polylog.Exact.Votes
