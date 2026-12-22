import Polylog.SplitRun

/-! The journal is newest first. Drop its length minus the desired time, then read the current root forest. Include time zero and the latest time. -/

namespace Polylog.Exact.SeedBits
open Compile Work Fund Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node node_injective)
open Fund.Packed (pairs point entryWord mask capture bufferWord)
open Fund.Packed.Numeric (clockWords clock_machine clock_value)
open LevelBits (vectorWord)
open JointBits (metric)
open EventBits (journal readLatest readLatest_machine readLatest_eq past past_machine past_eq)
open RootBits (row row_machine trial_eq)
open ScaleInput (trialInput trialValues)
open TrackBits (frame)
attribute [local irreducible] Model.run rootAnswer
attribute [local irreducible] WordList.mapWith

section
noncomputable def count (w : Word) := UnaryResources.lengthBits (Unary.count w)

noncomputable def count_machine : PolyComputes count :=
  let m := after Unary.count_machine UnaryResources.lengthBits_computes
  m

noncomputable def trial (w i : Word) :=
  let g := items w
  let l := accum w
  pack g (context w) (readLatest (vertices g) [] (past l (count l) i))

noncomputable def trial_machine {a b : Word → Word} (w : PolyComputes a) (i : PolyComputes b) :
    PolyComputes (fun x => trial (a x) (b x)) :=
  let g := after w items_computes
  let l := after w accum_computes
  let log := past_machine l (after l count_machine) i
  pack_computes g (after w context_computes)
    (readLatest_machine (after g vertices_machine) (const_computes []) log)

noncomputable def timestamps (w : Word) := indices (true :: Unary.count (accum w))

noncomputable def timestamps_machine : PolyComputes timestamps :=
  let m := after (Compile.prepend true (after accum_computes Unary.count_machine)) indices_machine
  m

variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V)

def input := pack (graph node G) k.bits (journal node L)

theorem count_eq : count (journal node L) = L.length.bits := by
  rw [count,journal,listKey,Unary.count_eq,UnaryResources.lengthBits_eq,
    List.length_replicate,List.length_map]

theorem trial_eq_at (i : ℕ) :
    trial (input G k L) i.bits = trialInput node G k (L.read i none) := by
  dsimp only [trial]
  rw [input,items_pack,context_pack,accum_pack,count_eq,past_eq,vertices_eq]
  exact congrArg (pack (graph node G) k.bits)
    (readLatest_eq node (L.drop (L.length-i)) none G.verts)

theorem timestamps_eq :
    timestamps (input G k L) = listKey Nat.bits (List.range (L.length+1)) := by
  rw [timestamps,input,accum_pack,indices_eq,journal,listKey,Unary.count_eq,
    List.length_cons,List.length_replicate,List.length_map]
  rfl
end

/-! Replay every root answer on the same graph and budget. The row identity holds even when an optimizer response is absent. -/

section
noncomputable def atTime (run : Word → Word) (x : Word) :=
  let w := extractPrefix x
  row (vertices (items w)) (run (trial w (discardPrefix x)))

noncomputable def atTime_machine {run : Word → Word} (m : PolyComputes run) :
    PolyComputes (atTime run) :=
  let w := extractPrefix_computes
  row_machine (after (after w items_computes) vertices_machine)
    (after (trial_machine w discardPrefix_computes) m)

noncomputable def rows (run : Word → Word) (w : Word) := walk (atTime run) w (timestamps w)

noncomputable def rows_machine {run : Word → Word} (m : PolyComputes run) :
    PolyComputes (rows run) :=
  walk_machine (atTime_machine m) id_computes timestamps_machine

variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V)

theorem rows_eq (full : G.verts = Finset.univ) {run : Word → Word}
    (ok : ∀ T, run (trialInput node G k T) = Model.vectorCode (trialValues G b k T)) :
    rows run (input G k L) = SupplyBits.rowsOf (Origin.sheet G b k L.seed).tape := by
  let t := (Origin.sheet G b k L.seed).tape
  rw [rows,timestamps_eq]
  change walk _ _ _ = listKey (fun i => entryWord (frame t i)) (List.range (L.length+1))
  refine walk_eq (List.range (L.length+1)) Nat.bits (fun i => entryWord (frame t i)) ?_
  intro i _
  dsimp only [atTime]
  rw [extractPrefix_pairBits,discardPrefix_pairBits,trial_eq_at,ok,
    input,items_pack,vertices_eq]
  rw [trial_eq full b k (L.read i none)]
  rfl'
end

/-! The root stream has one matrix and no additional query dimension. Reuse the window error formula with a singleton dimension. -/

section
noncomputable def errorWord (b : ℕ) (g : Word) :=
  WindowBits.errorWord (card (vertices g)) (BinaryRational.encode ((1:ℕ):ℚ))
    (WindowBits.gridWord b g)

noncomputable def errorWord_machine (b : ℕ) (hb : 0 < b) : PolyComputes (errorWord b) :=
  WindowBits.errorWord_machine (after vertices_machine card_machine)
    (const_computes (BinaryRational.encode ((1:ℕ):ℚ))) (WindowBits.gridWord_machine b hb)

variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V)

theorem errorWord_eq (hb : 0 < b) :
    errorWord b (graph node G) =
      BinaryRational.encode (Origin.sheet G b k L.seed).tape.error := by
  rw [errorWord,vertices_eq,card_eq,WindowBits.gridWord,ScaleInput.mesh_eq node G b hb,
    UnaryResources.lengthBits_eq,List.length_replicate,BinaryRational.natWords_bits,WindowBits.errorWord_eq,one_mul]
  rfl

noncomputable def buffer (b : ℕ) (run : Word → Word) (w : Word) :=
  pairBits (errorWord b (items w),rows run w)

noncomputable def buffer_machine (b : ℕ) (hb : 0 < b) {run : Word → Word} (m : PolyComputes run) :
    PolyComputes (buffer b run) :=
  (after items_computes (errorWord_machine b hb)).pair (rows_machine m)

theorem buffer_eq (hb : 0 < b) (full : G.verts = Finset.univ) {run : Word → Word}
    (ok : ∀ T, run (trialInput node G k T) = Model.vectorCode (trialValues G b k T)) :
    buffer b run (input G k L) = bufferWord (capture (Origin.sheet G b k L.seed).tape) := by
  have g : items (input G k L) = graph node G := items_pack ..
  rw [buffer,g,errorWord_eq G b k L hb,rows_eq G b k L full ok,OldBits.buffer_eq]
end

/-! A single fixed machine computes the feasibility bit and captured root tape for a trial on a journal. No reachability or final feasibility assumption is needed. -/

section
noncomputable def decision (run : Word → Word) (w : Word) :=
  (run (trial w (count (accum w)))).head?.getD false

noncomputable def decision_machine {run : Word → Word} (m : PolyComputes run) :
    PolyComputes (fun w => [decision run w]) :=
  let latest := after accum_computes count_machine
  after (after (trial_machine id_computes latest) m) head_computes

variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V)

theorem decision_eq {run : Word → Word}
    (ok : ∀ T, run (trialInput node G k T) = Model.vectorCode (trialValues G b k T)) :
    decision run (input G k L) = (Compute.query G b k L).isSome := by
  have len : count (accum (input G k L)) = L.length.bits := by
    rw [input,accum_pack,count_eq]
  rw [decision,len,trial_eq_at,EventLog.last,ok,ScaleInput.trialValues,Compile.result,
    Model.vectorCode,Compute.query]
  cases (mainModel G (k / Units.den G) (L.latest none)).run (chooseScale G.verts.card b).meshSize
    <;> rfl

theorem uniform_seed (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
      (k : ℕ) (L : EventLog V), G.verts = Finset.univ →
      run (input G k L) = (Compute.query G b k L).isSome ::
        bufferWord (capture (Origin.sheet G b k L.seed).tape) := by
  obtain ⟨run,⟨m⟩,ok⟩ := ScaleInput.uniform_trial b hb
  let buf := buffer_machine b hb m
  refine ⟨fun w => if decision run w then true :: buffer b run w else false :: buffer b run w,
    ⟨(decision_machine m).cond (Compile.prepend true buf) (Compile.prepend false buf)⟩,?_⟩
  intro V ord ft G rel k L full
  have eq := ok node node_injective G full k
  dsimp only
  rw [decision_eq G b k L eq,buffer_eq G b k L hb full eq]
  cases (Compute.query G b k L).isSome <;> rfl
end

end Polylog.Exact.SeedBits
