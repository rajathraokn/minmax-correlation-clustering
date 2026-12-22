import Polylog.MovementScan

/-! Save both the first-hit array and the compacted path. Every requested sampling time is in range even when the final endpoint is repeated. -/
namespace Polylog.Exact.MarkBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Motion
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open TrackBits (restrictVector restrictVector_eq restrictVector_machine number_range)
open WordList.Fold

noncomputable def fetchTime (x : Word) := readTime (discardPrefix x) (extractPrefix x)

noncomputable def fetchTime_machine : PolyComputes fetchTime :=
  readTime_machine discardPrefix_computes extractPrefix_computes

theorem sample_eq (data : ℕ → Word) (n : ℕ) (T : Finset ℕ) (bound : ∀ i ∈ T, i ≤ n) :
    walk fetchTime (listKey data (List.range (n+1)))
      (listKey Nat.bits ((List.range (T.card+2)).map (Motion.tick T n))) =
      listKey (data ∘ Motion.tick T n) (List.range (T.card+2)) := by
  simp only [listKey,List.map_map]
  refine walk_eq (List.range (T.card+2)) (Nat.bits ∘ Motion.tick T n)
    (data ∘ Motion.tick T n) ?_
  intro i _
  rw [fetchTime,discardPrefix_pairBits,extractPrefix_pairBits]
  exact readTime_eq data ((Motion.tick_facts T bound).2.1 i)

noncomputable def sample (x : Word) :=
  let indices := schedule (items x) (context x)
  pairBits (context x,walk fetchTime (accum x) indices)

noncomputable def sample_machine : PolyComputes sample :=
  let indices := schedule_machine items_computes context_computes
  context_computes.pair (walk_machine fetchTime_machine accum_computes indices)

noncomputable def run := sample ∘ prepare

noncomputable def run_machine : PolyComputes run := prepare_machine.comp sample_machine

variable {V A : Type} [LinearOrder V] [DecidableEq A] {f : ℕ → V × A → ℚ}
    (r : Reader V A f) (T : Finset V) (cols : List A) (b : ℕ) (z : ℚ) (n : ℕ)

theorem run_eq (unique : cols.Nodup) :
    let E := changes T cols.toFinset f b z n
    run (r.input T cols b z n) =
      pairBits (setKey (fun v => timeWord (crossing cols.toFinset f b z n v)) T,
        listKey (r.entries ∘ Motion.tick E n) (List.range (E.card+2))) := by
  dsimp only
  rw [run,Function.comp_apply,prepare_eq r T cols b z n unique]
  simp only [sample,items_pack,context_pack,accum_pack,schedule_eq]
  have h : ∀ i ∈ changes T cols.toFinset f b z n, i ≤ n := jump_time _ _
  rw [sample_eq r.entries n _ h]

end Polylog.Exact.MarkBits
