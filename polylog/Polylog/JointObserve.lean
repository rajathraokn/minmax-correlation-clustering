import Polylog.JointRead

/-! The sparse solver runs once. Its two projections are stored as arrays in any prescribed order. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open SparseBits (input retain retain_eq retain_machine namesWord)

theorem saved_names (p : Dense.Instance) (k : Var p.V → Word) (hk : Function.Injective k) :
    SparseBits.identifiers (retain (input p k)) = namesWord p k := by
  rw [SparseBits.input,retain_eq,SparseBits.identifiers_eq k hk]
  rfl

theorem uniform_saved :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I)
      (m : ℕ) (k : Var V → Word), Function.Injective k →
      ∀ (l : List I), run (pairBits (input (Model.packedProblem (D,m)) k,probes D k l)) =
        Fund.Packed.answerWord (Fund.Packed.store l (D.run m)) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := SparseBits.uniform
  let addr := after (after extractPrefix_computes retain_machine) SparseBits.identifiers_machine
  have h := after (pack_computes (after extractPrefix_computes hg) addr discardPrefix_computes)
    readBoth_machine
  refine ⟨_,⟨h⟩,?_⟩
  intro V I dv di D m k hk l
  let p := Model.packedProblem (D,m)
  have ids := saved_names p k hk
  rw [extractPrefix_pairBits,discardPrefix_pairBits,eq p k hk,ids]
  exact readBoth_eq D m k hk l

end Polylog.Exact.JointBits
