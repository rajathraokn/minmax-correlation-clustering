import Polylog.TaskRun

/-! An empty job terminates without a read. Otherwise the first failed level supplies the entire error payload. Only success produces more jobs. -/

namespace Polylog.Exact.HandleBits
open Compile Shared.LP Work Fund Fund.Sheet Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node)
open WordList.Fold
open Fund.Packed (axes bufferWord capture)
open LevelBits (initial initial_eq initial_machine vectorWord)
open VisitBits (desc)
open MarkBits (timeWord)
open Fund.Front (State Job expand pending failure step valid start)
open TaskBits (job fault job_eq fault_eq pick_eq)
attribute [local irreducible] Lookup.pick Reader.walk Schedule.Source.prepare
attribute [local irreducible] Model.run jointAnswer Samples.offset
attribute [local instance] OldBits.planHard

section
def handle (detect children : Word → Word) (w : Word) :=
  if decide (w = []) then [true] else
  let src := discardPrefix w
  let e := detect src
  if e.head?.getD false then false :: pairBits (src,e) else true :: children w

noncomputable def handle_machine {d c : Word → Word} (detect : PolyComputes d)
    (children : PolyComputes c) : PolyComputes (handle d c) :=
  let src := discardPrefix_computes
  let e := after src detect
  let bad := Compile.prepend false (src.pair e)
  isEmpty_computes.cond (const_computes [true])
    ((after e head_computes).cond bad (Compile.prepend true children))

theorem handle_pair (d c : Word → Word) (fuel src : Word) :
    handle d c (pairBits (fuel,src)) =
      if (d src).head?.getD false then false :: pairBits (src,d src)
      else true :: c (pairBits (fuel,src)) := by
  have pos : pairBits (fuel,src) ≠ [] := by
    intro eq
    have e := congrArg List.length eq
    rw [pairBits_length,List.length_nil] at e
    omega
  simp only [handle,pos,decide_false,Bool.false_eq_true,ite_false,discardPrefix_pairBits]
end

/-! A reached nonterminal job reads exactly the selected visit. The error key retains the failed level, even when its binary value is empty. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem live_eq (path : Track G b k L x a r u) (large : ¬r.small)
    (d c : Word → Word) (n : ℕ)
    (detect : d (desc L u) = timeWord (failure (source u.ready).prepare))
    (children : ∀ M, (source u.ready).prepare = .ok M →
      c (pairBits ((n+1).bits,desc L u)) =
        listKey (job G b k L x) (M.tickets.map (Front.issue (Machine.plan G b k) n a M))) :
    handle d c (job G b k L x ⟨n+1,a,r⟩) =
      StackBits.encode (job G b k L x) (fault G b k L x)
        (expand (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x) ⟨n+1,a,r⟩) := by
  rw [job_eq path n large,handle_pair,detect,expand,ite_eq_right large,Lookup.read,pick_eq path]
  simp only [Option.map_some,Sheet.input]
  cases e : (source u.ready).prepare with
  | error i =>
    change false :: pairBits (desc L u,timeWord (some i)) =
      false :: fault G b k L x ⟨a,r,some i⟩
    rw [fault_eq path]
  | ok M =>
    change true :: c (pairBits ((n+1).bits,desc L u)) =
      true :: listKey (job G b k L x) (M.tickets.map (Front.issue (Machine.plan G b k) n a M))
    rw [children M e]
end

/-! Fix the machine before the graph and its journal. The reachability invariant supplies a descriptor for every head that survives both stopping tests. -/

section
theorem uniform_handler (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V},
      G.verts = Finset.univ → Compute.Good G b k L → Compute.query G b k L = some x →
      StackBits.Simulates (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x)
        (job G b k L x) (fault G b k L x) run (Store.root G b k x) := by
  obtain ⟨d,⟨md⟩,detect⟩ := FirstBits.uniform_failure b hb
  obtain ⟨c,⟨mc⟩,children⟩ := TaskBits.uniform_children b hb
  refine ⟨handle d c,⟨handle_machine md mc⟩,?_⟩
  intro V ord ft G rel k L x full good query j reach _
  rcases j with ⟨(_ | n),a,r⟩
  · rfl
  change Compute.Reach G b k L x a r at reach
  by_cases small : r.small
  · rw [expand,ite_eq_left small]
    have stop : job G b k L x ⟨n+1,a,r⟩ = [] := by simp [job,small]
    rw [stop]
    rfl
  obtain ⟨u,path⟩ := Compute.trackAt G b k L x good query a r reach small
  exact live_eq path small d c n (detect full good path)
    (fun _ done => children full good path done n)
end

end Polylog.Exact.HandleBits
