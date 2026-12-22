import Polylog.RoomRun

/-! Reuse one polynomial counter twice. The output is empty for an absent root, a singleton on a successful sweep and an encoded fault otherwise. -/

namespace Polylog.Exact.PassBits
open Compile Work Fund Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node)
open SeedBits (input)
attribute [local irreducible] Model.run rootAnswer Lookup.pick

section
def drive (start sweep : Word → Word) (counter : Word → Word) (w : Word) :=
  if decide (start w = []) then [] else
  let c := counter (items w)
  sweep (pack c c (start w))

noncomputable def drive_machine {start sweep counter : Word → Word}
    (a : PolyComputes start) (s : PolyComputes sweep) (m : PolyComputes counter) :
    PolyComputes (drive start sweep counter) :=
  let c := after items_computes m
  (after a isEmpty_computes).cond (const_computes []) (after (pack_computes c c a) s)

theorem rejected (start sweep counter : Word → Word) (w : Word) (eq : start w = []) :
    drive start sweep counter w = [] := by
  simp only [drive,eq,decide_true,ite_true]

theorem started (start sweep counter : Word → Word) (w init : Word) (eq : start w = true :: init) :
    drive start sweep counter w = sweep (pack (counter (items w)) (counter (items w))
      (true :: init)) := by
  simp [drive,eq]
end

/-! The only external data to a sweep are the graph, binary price index and journal. Both time and space counters are generated from the graph. -/

section
theorem uniform_pass (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V}, G.verts = Finset.univ → ∀ good : Compute.Good G b k L,
      k ≤ Units.hi G →
      (Compute.query G b k L = none → run (input G k L) = []) ∧
      ∀ {x : RootPoint V} (query : Compute.query G b k L = some x),
      run (input G k L) = StackBits.result (TaskBits.fault G b k L x)
        (Front.failure (Compute.traceAt G b k L x good query).val) := by
  obtain ⟨start,⟨a⟩,init⟩ := BeginBits.uniform_begin b hb
  obtain ⟨sweep,⟨s⟩,step⟩ := SweepBits.uniform_sweep b hb
  obtain ⟨p,size⟩ := RoomBits.polynomial b hb
  let C := PolynomialCounter.choose p
  refine ⟨drive start sweep C.word,⟨drive_machine a s C.computes⟩,?_⟩
  intro V ord ft G rel k L full good budget
  have eq := init full good
  constructor
  · intro no
    rw [no] at eq
    exact rejected start sweep C.word _ eq
  · intro x query
    rw [query] at eq
    have live : start (input G k L) = SweepBits.init G b k L x := eq
    have c := C.word_length (graph node G)
    have h := size full good
    have g : items (input G k L) = graph node G := items_pack _ _ _
    simp only [drive,g,live]
    exact step full good budget query _ _ (h.1.trans_eq c.symm) (h.2.1.trans_eq c.symm)
end

end Polylog.Exact.PassBits
