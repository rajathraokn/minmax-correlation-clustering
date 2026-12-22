import Polylog.WidthRun

/-! The remaining implementation problem is a single local operation on the current job and its already returned children. Neither the final ledger nor an unrolled tree is an input. -/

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
def Handler (b : ℕ) (f : Word → Word) : Prop :=
  ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {k : ℕ} {L : EventLog V} {x : RootPoint V} {cap : Ledger V},
    G.verts = Finset.univ → Compute.Good G b k L → k ≤ Units.hi G →
    Compute.query G b k L = some x → Capped G b cap →
    ReplyBits.Implements (job G b k L x) (answer G)
      (localSolver G b k L x) (legal G b k L x cap) f

noncomputable def readout (f : Word → Word) (c w stack : Word) :=
  if stack.head?.getD false then
    true :: extractPrefix (ReplyBits.execute f c (startJob w stack))
  else []

noncomputable def readout_machine {f clock seed : Word → Word}
    (m : PolyComputes f) (t : PolyComputes clock) (s : PolyComputes seed) :
    PolyComputes (fun w => readout f (clock (items w)) w (seed w)) :=
  let work := ReplyBits.execute_machine m (after items_computes t) (start_machine id_computes s)
  let result := Compile.prepend true (after work extractPrefix_computes)
  (after s head_computes).cond result (const_computes [])
end

/-! For an accepted terminal log, specialize the replay clock to the actual total volume. Bound both counters from the successful extraction before applying the frame simulation. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {s : Compute.State V} {x : RootPoint V} {d : Blueprint V}
    {f : Word → Word}

theorem readout_ok (handler : Handler b f) (full : G.verts = Finset.univ)
    (pos : 0 < G.verts.card) (hb : 0 < b) (budget : k ≤ Units.hi G)
    (inv : (referenceStore G b k).inv s)
    (query : (referenceStore G b k).query G k s = some x)
    (trace : (referenceStore G b k).trace G b k s x = .ok d)
    (c : Word) (allowed : allowance G b s.2.2 ≤ c.length) :
    readout f c (SeedBits.input G k s.2.2) (SweepBits.init G b k s.2.2 x) =
      labels G (some (Blueprint.extract (Machine.plan G b k) d)) := by
  let P := Machine.plan G b k
  let r := Store.root G b k x
  let read := Lookup.read (Lookup.pick G b k) s.2.2 x
  have good : Compute.Good G b k s.2.2 := ⟨pos,hb,s.1,s.2.1,inv⟩
  have q : Compute.query G b k s.2.2 = some x := query
  have walked : Reader.walk P read r.k [] r = .ok d := trace
  have ne : P.G.verts.Nonempty := Finset.card_pos.mp pos
  have last : Capped G b (Replay.resultOf P d).2 := (Tally.successful pos hb inv query trace).2
  have clock : 2 * (Tally.volume P d - 1) + 1 ≤ Replay.ticks G.verts.card :=
    Nat.succ_le_succ (Nat.mul_le_mul_left 2 ((Nat.sub_le ..).trans
      (Tally.graph_bound pos hb inv query trace)))
  have ok := ReplyBits.execute_eq (handler full good budget q last)
    (Replay.root_proper ne walked) (Replay.root_covers ne walked) c
    (width full good budget q last allowed)
    (clock.trans ((time_le G b s.2.2).trans allowed))
  have start : (SweepBits.init G b k s.2.2 x).head?.getD false = true := rfl
  rw [readout,ite_eq_left start,start_eq,ok,project]
  exact congrArg (fun y => labels G (some y)) (Bare.extract_eq P d)
end

/-! Separate rejection from a successful terminal walk before invoking the local handler. The unsuccessful branch needs no estimate for a label computation. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {s : Compute.State V} {f : Word → Word}

theorem readout_eq (handler : Handler b f) (full : G.verts = Finset.univ)
    (pos : 0 < G.verts.card) (hb : 0 < b) (budget : k ≤ Units.hi G)
    (inv : (referenceStore G b k).inv s)
    (done : (referenceStore G b k).step G b k s =
      .inl ((referenceStore G b k).package G b k))
    (c : Word) (allowed : allowance G b s.2.2 ≤ c.length) :
    readout f c (SeedBits.input G k s.2.2)
        (((Compute.query G b k s.2.2).map (SweepBits.init G b k s.2.2)).getD []) =
      labels G (VerdictBits.test G b k) := by
  let C := referenceStore G b k
  rw [← Replay.terminal pos hb inv done]
  change C.step G b k s = .inl (C.package G b k) at done
  rw [Store.step] at done
  cases query : C.query G k s with
  | none =>
    have q : Compute.query G b k s.2.2 = none := query
    rw [Replay.fromLog,q]
    rfl
  | some x =>
    have q : Compute.query G b k s.2.2 = some x := query
    rw [query] at done
    dsimp only at done
    cases trace : C.trace G b k s x with
    | error => rw [trace] at done; contradiction
    | ok page =>
      rw [q,Replay.fromLog_some pos hb inv query trace]
      exact readout_ok handler full pos hb budget inv query trace c allowed
end

end Polylog.Exact.LabelBits
