import Polylog.AffWord

/-! Rename one full block by a transformation on the variable word.
The generic version will also apply to the slots of a joint LP. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
variable {V : Type} {k k' : Var V → Word} {f : ℕ → ℕ} {g : Word → Word}

def renameTerm (g : Word → Word) (x : Word) :=
  pairBits (g (extractPrefix (discardPrefix x)),discardPrefix (discardPrefix x))

noncomputable def renameTerm_machine (m : PolyComputes g) :
    PolyComputes (renameTerm g) :=
  (after (first discardPrefix_computes) m).pair (second discardPrefix_computes)

def renameRow (g : Word → Word) (x : Word) :=
  pairBits (walk (renameTerm g) [] (extractPrefix x),discardPrefix x)

noncomputable def renameRow_machine (m : PolyComputes g) :
    PolyComputes (renameRow g) :=
  (walk_machine (renameTerm_machine m) (const_computes []) extractPrefix_computes).pair
    discardPrefix_computes

theorem renameRow_eq (ok : ∀ v, k' (v.move f) = g (k v)) (r : Aff V) :
    renameRow g (row k r) = row k' (r.move f) := by
  simp only [renameRow,walk,renameTerm,row,terms,term,extractPrefix_pairBits,
    discardPrefix_pairBits,WordList.mapWith_encode,List.map_map,Function.comp_def,Aff.move,ok]

def renameRows (g : Word → Word) (x : Word) :=
  walk (renameRow g ∘ discardPrefix) [] x

noncomputable def renameRows_machine (m : PolyComputes g) :
    PolyComputes (renameRows g) :=
  walk_machine (discardPrefix_computes.comp (renameRow_machine m)) (const_computes []) id_computes

theorem renameRows_eq (ok : ∀ v, k' (v.move f) = g (k v)) (rs : Rows V) :
    renameRows g (rows k rs) = rows k' (move f rs) := by
  simp only [renameRows,walk,rows,move,WordList.mapWith_encode,List.map_map,
    Function.comp_def,discardPrefix_pairBits,renameRow_eq ok]

def baseVar (w : Word) := false :: false :: w
noncomputable def baseVar_machine : PolyComputes baseVar :=
  prepend false (WordOperations.prefix_computes false)

end Polylog.Exact.Compile
