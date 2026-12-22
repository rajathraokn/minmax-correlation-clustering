import Polylog.LevelPoint

/-! Endpoints of an encoded history are obtained by two list operations. The table body consists of the two shared metrics and the timed path. The caller retains the unchanged scale parameters. -/
namespace Polylog.Exact.LevelBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open JointBits (metric project project_machine project_eq)
open MarkBits (timeWord crossing columns)
open WordList.Fold

def initial (w : Word) := WordList.head w
def finalWord (w : Word) := WordList.head (WordList.reverse w)

noncomputable def initial_machine : PolyComputes initial := WordList.head_computes
noncomputable def finalWord_machine : PolyComputes finalWord :=
  WordList.reverse_computes.comp WordList.head_computes

theorem initial_eq (f : ℕ → Word) (n : ℕ) :
    initial (listKey f (List.range (n+1))) = f 0 := by
  rw [initial,listKey,List.range_succ_eq_map,List.map_cons,WordList.encode,WordList.head_cons]

theorem finalWord_eq (f : ℕ → Word) (n : ℕ) :
    finalWord (listKey f (List.range (n+1))) = f n := by
  rw [finalWord,listKey,List.range_succ,List.map_append,List.map_singleton,WordList.reverse_encode,
    List.reverse_append,List.reverse_singleton,List.singleton_append,WordList.encode,
    WordList.head_cons]

def pathWord {V : Type} [LinearOrder V] [Fintype V] (t : Anchor.Table V) :=
  listKey (fun i => vectorWord (axes V) (t.path i)) (List.range (t.N+1))

def body {V : Type} [LinearOrder V] [Fintype V] (t : Anchor.Table V) :=
  pack (metric t.t₀) (metric t.t) (pathWord t)

def optional {V : Type} [LinearOrder V] [Fintype V] : Option (Anchor.Table V) → Word
  | none => [false]
  | some t => true :: body t

end Polylog.Exact.LevelBits
