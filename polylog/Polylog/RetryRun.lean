import Polylog.PatchRun

/-! Save the last journal verbatim at termination. A missing root and a successful sweep both stop the trial. Their final root answers can be distinguished later. -/

namespace Polylog.Exact.RetryBits
open Compile Work Fund Shared.LP Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open EventBits (journal)
open ScaleInput (node)
open SeedBits (input)
open VisitBits (desc)
open TaskBits (fault)
attribute [local irreducible] Lookup.pick Reader.walk Model.run jointAnswer Samples.offset

section
noncomputable def act (b : ℕ) (w msg : Word) :=
  if decide (msg = []) then false :: w else
  if msg.head?.getD false then false :: w else
  let src := extractPrefix msg.tail
  let j := (discardPrefix msg.tail).tail
  true :: pack (items w) (context w) (PatchBits.save b src j)

noncomputable def act_machine (b : ℕ) (hb : 0 < b) {a c : Word → Word}
    (w : PolyComputes a) (msg : PolyComputes c) :
    PolyComputes (fun x => act b (a x) (c x)) :=
  let stop := Compile.prepend false w
  let raw := after msg WordOperations.tail_computes
  let j := after (second raw) WordOperations.tail_computes
  let save := PatchBits.save_machine b hb (first raw) j
  let fresh := pack_computes (after w items_computes) (after w context_computes) save
  (after msg isEmpty_computes).cond stop
    ((after msg head_computes).cond stop (Compile.prepend true fresh))

noncomputable def advance (b : ℕ) (run : Word → Word) (w : Word) :=
  if w.head?.getD false then act b w.tail (run w.tail) else w

noncomputable def advance_machine (b : ℕ) (hb : 0 < b) {run : Word → Word} (h : PolyComputes run) :
    PolyComputes (advance b run) :=
  let w := WordOperations.tail_computes
  head_computes.cond (act_machine b hb w (after w h)) id_computes

theorem advance_live (b : ℕ) (run : Word → Word) (w : Word) :
    advance b run (true :: w) = act b w (run w) := rfl

theorem advance_done (b : ℕ) (run : Word → Word) (w : Word) :
    advance b run (false :: w) = false :: w := rfl
end

/-! A real fault cannot denote a failed lookup. The failed page supplies both the reason and the proof that this level is active. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {e : Fault V (Option ℕ)}

theorem reason (good : Compute.Good G b k L) (query : Compute.query G b k L = some x)
    (fail : Compute.Traced G b k L x (.error e))
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) e.need}
    (hit : Lookup.pick G b k L x e.atPath e.need = some u) :
    ∃ j, e.reason = some j ∧ u.data.active (chooseScale G.verts.card b) e.need j := by
  obtain ⟨J,S,h⟩ := good.memory
  have p := (reference_local G b k good.size good.positive).outcome good.size h (x := x) query
  rw [fail J S] at p
  have read : Lookup.read (Lookup.pick G b k) L x e.atPath e.need = .error e.reason := p.2.2
  rw [Lookup.read,hit] at read
  simp only [Option.map_some,Sheet.input] at read
  cases t : (Sheet.source u.ready).prepare with
  | ok M => rw [t] at read; contradiction
  | error j =>
    rw [t] at read
    refine ⟨j,(Except.error.inj read).symm,?_⟩
    rw [Schedule.Source.prepare] at t
    exact (Schedule.load_error t).1

theorem repair (full : G.verts = Finset.univ) (good : Compute.Good G b k L)
    (query : Compute.query G b k L = some x) (fail : Compute.Traced G b k L x (.error e))
    (J : Journal) (S : Shelf V) :
    act b (input G k L) (false :: fault G b k L x e) =
      true :: input G k ((referenceStore G b k).commit (J,S,L) x e).2.2 := by
  have p := Compute.failedAt G b k L x good query e fail
  let z := Compute.visitAt G b k L x good query e.atPath e.need p.1 p.2
  have path := Lookup.picked z.property
  obtain ⟨j,eq,live⟩ := reason good query fail z.property
  have target : ((referenceStore G b k).commit (J,S,L) x e).2.2 =
      L.save z.val.owner (z.val.patch j) := by
    let D := (Lookup.notebook G b k (Lookup.pick G b k)).registry
    change (D.update (S,L) x e).2.2 = _
    have hit : D.lookup (S,L) x e.atPath e.need = some z.val := z.property
    rw [Registry.update,hit,eq]
    rfl
  rw [target,fault,TaskBits.token_eq path,eq]
  change true :: pack (items (input G k L)) (context (input G k L))
    (PatchBits.save b (extractPrefix (pairBits (desc L z.val,true :: j.bits)))
      (discardPrefix (pairBits (desc L z.val,true :: j.bits))).tail) = _
  rw [extractPrefix_pairBits,discardPrefix_pairBits,List.tail_cons,
    PatchBits.save_eq good.positive full path j live]
  simp only [input,items_pack,context_pack]
end

/-! One polynomial machine simulates a pass on the reference state. Its code projects away the shelf and the accounting journal, keeping only the event log. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (k : ℕ)

def code (s : Compute.State V) := input G k s.2.2

def result (s : Compute.State V) : Package V ⊕ Compute.State V → Word
  | .inl _ => false :: code G k s
  | .inr t => true :: code G k t

theorem uniform_advance (b : ℕ) (hb : 0 < b) :
    ∃ f : Word → Word, Nonempty (PolyComputes f) ∧ (∀ w, f (false :: w) = false :: w) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {s : Compute.State V}, G.verts = Finset.univ → 0 < G.verts.card →
      k ≤ Units.hi G → (referenceStore G b k).inv s →
      f (true :: code G k s) = result G k s ((referenceStore G b k).step G b k s) := by
  obtain ⟨run,⟨m⟩,ok⟩ := PassBits.uniform_pass b hb
  refine ⟨advance b run,⟨advance_machine b hb m⟩,advance_done b run,?_⟩
  rintro V ord ft G rel k ⟨J,S,L⟩ full pos budget inv
  have good : Compute.Good G b k L := ⟨pos,hb,J,S,inv⟩
  have pass := ok full good budget
  rw [advance_live,Store.step]
  change act b (input G k L) (run (input G k L)) = _
  cases q : Compute.query G b k L with
  | none =>
    have eq : (referenceStore G b k).query G k (J,S,L) = none := q
    rw [eq,pass.1 q]
    rfl
  | some x =>
    have eq : (referenceStore G b k).query G k (J,S,L) = some x := q
    let z := Compute.traceAt G b k L x good q
    rw [eq,pass.2 q]
    dsimp only
    rw [z.property J S]
    cases t : z.val with
    | ok d => rfl
    | error e => exact repair full good q (fun J S => (z.property J S).trans t) J S
end

end Polylog.Exact.RetryBits
