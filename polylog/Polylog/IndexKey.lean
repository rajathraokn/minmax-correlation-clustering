import Polylog.GraphFirstSpec

/-! A shared lookup on an ordered list. Every key is paired with
its binary position. Finding the first tagged match recovers idxOf
even when the list is not duplicate-free. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith

noncomputable def numbered (w : Word) :=
  WordList.Zip.run (pairBits (w,WordList.Indices.run w))

noncomputable def numbered_machine : PolyComputes numbered :=
  let m := after (id_computes.pair WordList.Indices.run_computes) WordList.Zip.run_computes
  m

noncomputable def index (k w : Word) := discardPrefix (fetch k (numbered w))

noncomputable def index_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => index (f x) (g x)) :=
  second (fetch_machine a (after b numbered_machine))

variable {A : Type} [BEq A] [LawfulBEq A] (c : A → Word) (hc : Function.Injective c)
include hc

theorem numbered_find {x : A} {l : List A} (mem : x ∈ l) (i : ℕ) :
    (((l.map c).zip ((List.range' i l.length).map Nat.bits)).map pairBits).find?
      (fun p => matchesKey (pairBits (c x,p))) =
      some (pairBits (c x,(i + l.idxOf x).bits)) := by
  induction l generalizing i with
  | nil => simp at mem
  | cons y l ih =>
    rw [List.length_cons,List.range'_succ,List.map_cons,List.map_cons,List.zip_cons_cons,
      List.map_cons,List.find?_cons,matchesKey,extractPrefix_pairBits,discardPrefix_pairBits,
      extractPrefix_pairBits,Agree.pair]
    by_cases h : x = y
    · subst y; simp
    · have h' := mt (@hc x y) h
      rw [List.idxOf_cons_ne l (Ne.symm h),show i + (l.idxOf x).succ = i+1+l.idxOf x by omega]
      simp only [h',decide_false]
      exact ih ((List.mem_cons.mp mem).resolve_left h) _

theorem index_eq {x : A} {l : List A} (mem : x ∈ l) :
    index (c x) (listKey c l) = (l.idxOf x).bits := by
  rw [index,fetch,numbered,listKey,WordList.Indices.run_encode,List.length_map,
    WordList.Zip.run_encode,WordList.Find.run_encode,List.range_eq_range',
    numbered_find c hc mem,Nat.zero_add,WordList.Find.optionEncode,List.tail_cons,discardPrefix_pairBits]

end Polylog.Exact.JointBits
