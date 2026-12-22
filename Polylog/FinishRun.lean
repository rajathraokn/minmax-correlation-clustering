import Polylog.LaunchRun
import Polylog.FocusRun

/-! Rerun the selected trial once to recover its terminal log. A rejected trial also returns an encoded option. -/

namespace Polylog.Exact.LabelBits
open Compile Work Fund
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node bagBound)
open SizeBits (packLimit pairLimit pair_size pack_size)
open Fund.Replay (RequestJob Answer)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick

section
theorem uniform_trial (b : ℕ) (hb : 0 < b) {f : Word → Word}
    (m : PolyComputes f) (handler : Handler b f) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ}, G.verts = Finset.univ → 0 < G.verts.card → k ≤ Units.hi G →
      run (SeedBits.input G k []) = labels G (VerdictBits.test G b k) := by
  obtain ⟨p,hp⟩ := polynomial b hb
  obtain ⟨seed,⟨a⟩,initial⟩ := BeginBits.uniform_begin b hb
  obtain ⟨trial,⟨t⟩,result⟩ := HaltBits.uniform_trial b hb
  let c := PolynomialCounter.choose p
  let output := fun w => readout f (c.word (items w)) w (seed w)
  refine ⟨fun w => output (trial w),⟨after t (readout_machine m c.computes a)⟩,?_⟩
  intro V ord ft G rel k full pos budget
  obtain ⟨s,inv,done,eq⟩ := result full pos budget
  have good : Compute.Good G b k s.2.2 := ⟨pos,hb,s.1,s.2.1,inv⟩
  have allowed : allowance G b s.2.2 ≤ (c.word (graph node G)).length := by
    rw [PolynomialCounter.word_length]
    exact hp full good
  dsimp only [output]
  rw [eq,RetryBits.code,initial full good]
  have first : items (SeedBits.input G k s.2.2) = graph node G := items_pack _ _ _
  rw [first]
  exact readout_eq handler full pos hb budget inv done _ allowed
end

/-! A graph with no vertices returns a present empty vector. With vertices, run a single label trial on the selected price. The leading tag distinguishes price zero from a failed search. -/

section
def finish (price trial : Word → Word) (w : Word) :=
  if decide (w = []) then [true] else
  if (price w).head?.getD false then trial (pack w (price w).tail []) else []

noncomputable def finish_machine {price trial : Word → Word} (p : PolyComputes price)
    (t : PolyComputes trial) : PolyComputes (finish price trial) :=
  let initial := pack_computes id_computes (after p WordOperations.tail_computes)
    (const_computes [])
  let named := (after p head_computes).cond (after initial t) (const_computes [])
  isEmpty_computes.cond (const_computes [true]) named

theorem uniform_full (b : ℕ) (hb : 0 < b) {f : Word → Word}
    (m : PolyComputes f) (handler : Handler b f) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard],
      G.verts = Finset.univ → run (graph node G) = labels G (Fund.solve G b hb) := by
  obtain ⟨price,⟨p⟩,search⟩ := BisectBits.uniform_budget b hb
  obtain ⟨trial,⟨t⟩,read⟩ := uniform_trial b hb m handler
  refine ⟨finish price trial,⟨finish_machine p t⟩,?_⟩
  intro V ord ft G rel full
  rw [Fund.solve_eq,referenceSolve,Store.solve]
  by_cases empty : G.verts.card = 0
  · have zero := Finset.card_eq_zero.mp empty
    rw [ite_eq_left empty]
    simp [finish,graph,labels,vector,zero,listKey,WordList.encode]
  have pos := Nat.pos_of_ne_zero empty
  have nonempty : graph node G ≠ [] := by
    intro h
    have le := LevelBits.graph_vertices node G
    rw [h,List.length_nil] at le
    exact empty (Nat.eq_zero_of_le_zero le)
  rw [ite_eq_right empty]
  change _ = labels G (Budget.run (VerdictBits.test G b) (Units.hi G))
  obtain ⟨choice,eq,le,ans⟩ := search G full pos
  simp only [finish,nonempty,decide_false,eq,← ans]
  cases choice with
  | none => rfl
  | some k => exact read full pos (le k rfl)
end

/-! Transfer the finite solver without changing its input or output strings. This theorem isolates the remaining local implementation premise. -/

section
theorem uniform_vertices (b : ℕ) (hb : 0 < b) {f : Word → Word}
    (m : PolyComputes f) (handler : Handler b f) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] (G : Graph V) [DecidableRel G.hard],
      run (graph (Induced.name G) G) = labels G (Induced.solveOn G b hb) := by
  obtain ⟨run,n,ok⟩ := uniform_full b hb m handler
  refine ⟨run,n,?_⟩
  intro V ord G rel
  rw [Induced.same_input,ok (Induced.focus G) rfl,Induced.solveOn]
  cases Fund.solve (Induced.focus G) b hb with
  | none => rfl
  | some g =>
    simp only [Option.map_some,labels,vector,Induced.labels]
end

end Polylog.Exact.LabelBits
