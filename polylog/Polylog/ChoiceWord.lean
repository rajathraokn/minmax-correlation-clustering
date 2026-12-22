import Polylog.Votes

/-! A slot selects between two fixed words. An as-yet-unvisited
position selects the default. The mask is a list of singleton words.
A single lookup suffices even for a missing position. -/
namespace Polylog.Exact.Votes
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

structure Choice where
  index : ℕ
  yes : Word
  no : Word

def enabled (bs : List Bool) (i : ℕ) := bs[i]?.getD false
def chosen (bs : List Bool) (p : Choice) := if enabled bs p.index then p.yes else p.no
def cell (p : Choice) := WordList.Fold.pack p.index.bits p.yes p.no
def cells (ps : List Choice) := WordList.encode (ps.map cell)

def hitArg (x : Word) :=
  pairBits (WordList.Fold.items (discardPrefix x),extractPrefix x)

def hit (x : Word) := (WordList.Lookup.run (hitArg x)).head?.getD false

def chooseWord (x : Word) :=
  if hit x then WordList.Fold.context (discardPrefix x)
  else WordList.Fold.accum (discardPrefix x)

noncomputable def hit_machine : PolyComputes (fun x => [hit x]) :=
  (((discardPrefix_computes.comp WordList.Fold.items_computes).pair extractPrefix_computes).comp
    WordList.Lookup.run_computes).comp head_computes

noncomputable def choose_machine : PolyComputes chooseWord :=
  hit_machine.cond (discardPrefix_computes.comp WordList.Fold.context_computes)
    (discardPrefix_computes.comp WordList.Fold.accum_computes)

theorem hit_eq (bs : List Bool) (p : Choice) :
    hit (pairBits (code bs,cell p)) = enabled bs p.index := by
  simp only [hit,hitArg,discardPrefix_pairBits,extractPrefix_pairBits,cell,WordList.Fold.items_pack,
    code,WordList.Lookup.run_encode,List.getElem?_map,enabled]
  cases bs[p.index]? <;> rfl

theorem choose_eq (bs : List Bool) (p : Choice) :
    chooseWord (pairBits (code bs,cell p)) = chosen bs p := by
  rw [chooseWord,hit_eq,discardPrefix_pairBits,cell,WordList.Fold.context_pack,
    WordList.Fold.accum_pack]
  rfl

def pick := WordList.mapWith chooseWord
noncomputable def pick_machine : PolyComputes pick :=
  WordList.mapWith_computes choose_machine

theorem pick_eq (bs : List Bool) (ps : List Choice) :
    pick (pairBits (code bs,cells ps)) = WordList.encode (ps.map (chosen bs)) := by
  simp only [pick,cells,WordList.mapWith_encode,List.map_map,Function.comp_def,choose_eq]

end Polylog.Exact.Votes
