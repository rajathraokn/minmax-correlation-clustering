import Polylog.GraphRoot

/-! Join the graph rows and retained system, then enumerate ordered
pairs exactly as in mainModel. This intermediate input still contains
the retained affine rows. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open WordList.Fold
open Shared (Net)

def position (x : Word) :=
  pairBits (discardPrefix x,entry (Nat.bits 0) (discardPrefix x))

noncomputable def position_machine : PolyComputes position :=
  discardPrefix_computes.pair (entry_machine (const_computes (Nat.bits 0)) discardPrefix_computes)

noncomputable def matrixRequests (w : Word) := walk position [] (cross (vertices w) (vertices w))

noncomputable def matrixRequests_machine : PolyComputes matrixRequests :=
  walk_machine position_machine (const_computes []) (cross_machine vertices_machine vertices_machine)

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (G : Graph V)
    [DecidableRel G.hard] (B : ℚ) (T : Net V) (m : ℕ)

theorem matrixRequests_eq :
    matrixRequests (graph c G) = WordList.encode
      ((mainModel G B T).order.map (record (mainModel G B T) (varKey c) (duo c c))) := by
  rw [matrixRequests,vertices_eq,setKey,cross_eq]
  refine walk_eq (G.verts.sort.product G.verts.sort) (duo c c)
    (record (mainModel G B T) (varKey c) (duo c c)) (fun p _ => ?_)
  rw [position,discardPrefix_pairBits]
  rfl

def starter :=
  pack (graph c G) (BinaryRational.encode B)
    (pairBits (rows (varKey c) (Shared.LP.encode G B (T.emit G.verts 0 1)),List.replicate m true))

noncomputable def assemble (x : Word) :=
  pack (rootRows (items x) (context x) ++ extractPrefix (accum x))
    (matrixRequests (items x)) (discardPrefix (accum x))

noncomputable def assemble_machine : PolyComputes assemble :=
  pack_computes ((rootRows_machine items_computes context_computes).append (first accum_computes))
    (after items_computes matrixRequests_machine) (second accum_computes)

theorem assemble_eq :
    assemble (starter c G B T m) = raw (varKey c) (duo c c) (mainModel G B T) m := by
  rw [assemble,starter,items_pack,context_pack,accum_pack,extractPrefix_pairBits,
    discardPrefix_pairBits,rootRows_eq,matrixRequests_eq c G B T,append_rows]
  rfl

theorem uniform_root :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ {V : Type} [LinearOrder V] [Fintype V] (c : V → Word), Function.Injective c →
      ∀ (G : Graph V) [DecidableRel G.hard] (B : ℚ) (T : Net V) (m : ℕ),
      run (starter c G B T m) = Model.vectorCode (result (mainModel G B T) m) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := uniform
  refine ⟨g ∘ assemble,⟨assemble_machine.comp hg⟩,?_⟩
  intro V ord ft c hc G rel B T m
  rw [Function.comp_apply,assemble_eq,eq _ _ (varKey_injection c hc) (duo_injection hc hc)]

end Polylog.Exact.Compile
