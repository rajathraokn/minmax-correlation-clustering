import Polylog.DispatchRun

/-! The traversal compiler already implements the two operations required at a single ticket. Reuse its smallness test and child descriptor constructor, with no search over root histories. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)
open Replay (Answer)
open Replay.Matched (lastBook)
open LabelBits (answer book vector)
open ScaleInput (node)
open ProbeBits (sieve sieve_eq sieve_machine)
open Fund.Sheet Anchor
open VisitBits (desc)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick Schedule.Source.prepare
attribute [local instance] OldBits.planHard

section
def Issues (b : ℕ) (d : Word → Word) : Prop :=
  ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
    G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
    ∀ {M : Page V}, (source u.ready).prepare = .ok M → ∀ n : ℕ, ∀ t ∈ M.tickets,
      d (pairBits (pairBits ((n+1).bits,desc L u),EmitBits.code t)) =
        TaskBits.job G b k L x (Front.issue (Machine.plan G b k) n a M t)

theorem uniform_issue (b : ℕ) (hb : 0 < b) :
    ∃ d : Word → Word, Nonempty (PolyComputes d) ∧ Issues b d := by
  obtain ⟨skip,⟨test⟩,s⟩ := TinyBits.uniform_small b hb
  obtain ⟨child,⟨next⟩,c⟩ := NextBits.uniform_child b hb
  refine ⟨TaskBits.offer skip child,⟨TaskBits.offer_machine test next⟩,?_⟩
  intro V ord ft G rel k L x a r u full good path M done n t mem
  exact TaskBits.issue_eq good path done skip child n t mem (s full good path done t mem)
    (fun edge => c full good path edge)

noncomputable def prepare (b : ℕ) (parent param : Word) :=
  pack parent param (VisitBits.page b (discardPrefix parent))

noncomputable def prepare_machine (b : ℕ) (hb : 0 < b) {p q : Word → Word}
    (m : PolyComputes p) (e : PolyComputes q) :
    PolyComputes (fun w => prepare b (p w) (q w)) :=
  pack_computes m e (after (second m) (VisitBits.page_machine b hb))
end

/-! For any ticket in a filtered batch, build precisely its legal request word. The domain and current ledger are appended after computing the task, even if its descriptor is empty. -/

section
variable {V I : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {d make : Word → Word} {key : I → Word} {ticket : I → Ticket V}
    {domain : I → Finset V} {param : Word} {l : List I}

theorem forward_issued (issue : Issues b d) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D)
    (ok : Supplies key ticket domain make param l) (n : ℕ)
    (i : I) (hi : i ∈ l.filter (active D ticket domain)) (s : Ledger V) :
    forward d make (pack (environment D (pairBits ((n+1).bits,desc L u)) param)
      (key i) (book G s)) =
      LabelBits.job G b k L x
        ⟨Front.issue (Machine.plan G b k) n a D (ticket i),domain i,s⟩ := by
  obtain ⟨mem,pass⟩ := List.mem_filter.mp hi
  have keep : ¬(domain i = ∅ ∨ ticket i ∉ D.tickets) := of_decide_eq_true pass
  have hit : ticket i ∈ D.tickets := not_not.mp (not_or.mp keep).2
  rw [forward_eq D key ticket domain make _ param l ok d i mem,issue full good path done n _ hit]
  rfl
end

/-! Uniform execution of one complete old-child or window batch. Only the producer for the candidate list and the ticket and domain of each listed key varies between the two uses. -/

section
variable {V I : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    [DecidableEq I] {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {d make : Word → Word} {key : I → Word} {ticket : I → Ticket V}
    {domain : I → Finset V} {param : Word} {l : List I} {s cap : Ledger V}
    {out : Replay.Matched.Table I V} {cost : ℕ}

theorem dispatch_run (issue : Issues b d) (full : G.verts = Finset.univ)
    (good : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok D) (ok : Supplies key ticket domain make param l)
    (n : ℕ)
    (cover : Covers (LabelBits.localSolver G b k L x) (LabelBits.legal G b k L x cap)
      (Replay.gather
        (fun i => Replay.send (Machine.plan G b k) n a D (ticket i) (domain i)) l s) out cost) :
    ∃ z : List (I × Replay.Answer V), (Replay.Matched.lookup z,lastBook s z) = out ∧
      Runs (LabelBits.job G b k L x) (answer G) (LabelBits.legal G b k L x cap)
        (Replay.gather
          (fun i => Replay.send (Machine.plan G b k) n a D (ticket i) (domain i)) l s)
        out (tableWord G key s z)
        (dispatch d make (prepare b (pairBits ((n+1).bits,desc L u)) param) (listKey key l)
          (book G s)) := by
  let parent := pairBits ((n+1).bits,desc L u)
  have form : prepare b parent param = environment D parent param := by
    unfold prepare environment parent
    rw [discardPrefix_pairBits,VisitBits.page_eq full good path done]
  have one : Single (LabelBits.legal G b k L x cap) :=
    replay_single (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x) (Store.root G b k x) cap
  have rule := Replay.Matched.simple_send (Machine.plan G b k) n a D ticket domain
  have run := relay_run G key (LabelBits.job G b k L x) (forward d make)
    (environment D parent param) one rule cover (forward_issued issue full good path done ok n)
  rw [form]
  have sel := selected D key ticket domain make parent param l ok
  have eq : dispatch d make (environment D parent param) (listKey key l) (book G s) =
      relay (forward d make) (environment D parent param)
        (listKey key (l.filter (active D ticket domain))) (book G s) := by
    funext h
    rw [dispatch,sel]
  rw [eq]
  exact run
end

end Polylog.Exact.ReadBits
