import Polylog.CutReply

/-! Skip a terminal traversal job before querying the page. Return a vector of zero labels and preserve the original ledger. A live frame forwards its entire input to the local reader. -/

namespace Polylog.Exact.LabelBits
open Compile Work Fund Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node bagBound)
open SizeBits (packLimit pairLimit pair_size pack_size)
open Fund.Replay (RequestJob Answer)
attribute [local irreducible] Reader.walk Model.run Lookup.pick
open Fund.Sheet Anchor
open VisitBits (desc)
open ReadBits (Runs valueWord)
attribute [local irreducible] Schedule.Source.prepare
attribute [local instance] OldBits.planHard

section
def shell (core : Word → Word) (w : Word) :=
  let j := extractPrefix w
  if decide (items j = []) then false :: emptyOutput (accum j)
  else ReadBits.respond (core w)

noncomputable def shell_machine {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (shell f) :=
  let j := extractPrefix_computes
  (after (after j items_computes) isEmpty_computes).cond
    (Compile.prepend false (empty_machine (after j accum_computes)))
    (after m ReadBits.respond_machine)

def packet (w U book tape : Word) := pairBits (pack w U book,tape)

noncomputable def packet_machine {a b c d : Word → Word} (w : PolyComputes a) (U : PolyComputes b)
    (s : PolyComputes c) (t : PolyComputes d) :
    PolyComputes (fun z => packet (a z) (b z) (c z) (d z)) :=
  (pack_computes w U s).pair t

theorem shell_stop (f : Word → Word) (U s t : Word) :
    shell f (packet [] U s t) = false :: emptyOutput s := by
  simp only [shell,packet,extractPrefix_pairBits,items_pack,accum_pack,decide_true,ite_true]

theorem shell_live (f : Word → Word) (n src U s t : Word) :
    shell f (packet (pairBits (n,src)) U s t) =
      ReadBits.respond (f (packet (pairBits (n,src)) U s t)) := by
  have pos : pairBits (n,src) ≠ [] := by
    intro eq
    have e := congrArg List.length eq
    rw [pairBits_length,List.length_nil] at e
    omega
  simp only [shell,packet,extractPrefix_pairBits,items_pack,pos,decide_false,Bool.false_eq_true,
    ite_false]
end

/-! The preparation certificate can be recovered from any successful read on the reached path. It selects a unique page. The child interpreter need not handle failed preparation. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem page_ready (path : Track G b k L x a r u) {D : Page V}
    (hit : Lookup.read (Lookup.pick G b k) L x a r = .ok D) :
    (source u.ready).prepare = .ok D := by
  rw [Lookup.read,TaskBits.pick_eq path] at hit
  simp only [Option.map_some,Sheet.input] at hit
  cases h : (source u.ready).prepare with
  | error i => rw [h] at hit; contradiction
  | ok M =>
    rw [h] at hit
    cases hit
    rfl

noncomputable def PaidChildren (G : Graph V) [DecidableRel G.hard] (b k : ℕ) (L : EventLog V) (x : RootPoint V)
    (cap : Ledger V) (n : ℕ) (a : Address V) (D : Page V) (pages : Ticket V → Blueprint V) :=
  let P := Machine.plan G b k
  let M := Replay.context P (Lookup.read (Lookup.pick G b k) L x) (Store.root G b k x) cap
  ∀ t U, U ⊆ G.verts → Replay.Meets M (Replay.send P n a D t U)
    (Bare.run P (pages t) U) (Tally.count P (pages t) U)

theorem paid_children {D : Page V} {n : ℕ} {pages : Ticket V → Blueprint V}
    (cap : Ledger V) (reach : Compute.Reach G b k L x a r) (large : ¬r.small)
    (hit : Lookup.read (Lookup.pick G b k) L x a r = .ok D)
    (depth : a.length + (n+1) = (Store.root G b k x).k)
    (scanned : scan Blueprint.leaf
      (fun t => Reader.walk (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x)
        n (t::a) (D.request (Machine.plan G b k) t)) D.tickets = .ok pages) :
    PaidChildren G b k L x cap n a D pages := by
  refine Replay.send_ok D pages reach large hit depth scanned ?_
  intro t ht
  exact Replay.accounted cap n (.step reach large hit ht)
    (by rw [List.length_cons]; omega) (pages t) (scan_success scanned t ht)

def Core (b : ℕ) (f : Word → Word) : Prop :=
  ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {k : ℕ} {L : EventLog V} {x : RootPoint V} {cap : Ledger V}
    {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V} {n : ℕ} {pages : Ticket V → Blueprint V} {U : Finset V} {s : Ledger V},
    G.verts = Finset.univ → Compute.Good G b k L → k ≤ Units.hi G → Capped G b cap →
    Track G b k L x a r u → (source u.ready).prepare = .ok D →
    PaidChildren G b k L x cap n a D pages →
    U ⊆ G.verts → U.Nonempty →
    let P := Machine.plan G b k
    let z := Bare.run P (D.merge pages) U s
    Tally.Below z.2 cap →
    Runs (job G b k L x) (answer G) (legal G b k L x cap)
      (Replay.body P D (Replay.send P n a D) U s) z (answer G z)
      (fun t => f (packet (pairBits ((n+1).bits,desc L u)) (setKey node U) (book G s) t))
end

/-! On a proper frame only the successful part of a scan is visible. The resulting bit handler is uniform over all reached histories, including partial ones. -/

section
theorem Core.handler {b : ℕ} {f : Word → Word} (core : Core b f) : Handler b (shell f) := by
  intro V ord ft G rel k L x cap full good budget query last j z proper h hist
  have valid := ReadBits.from_history hist
  rcases j with ⟨⟨m,a,r⟩,U,s⟩
  let P := Machine.plan G b k
  let read := Lookup.read (Lookup.pick G b k) L x
  let req := job G b k L x
  let enc := answer G
  let ok := legal G b k L x cap
  let tape := listKey enc h
  obtain ⟨reach,depth,sub,ne,le,d,walked,result⟩ := proper
  change a.length + m = (Store.root G b k x).k at depth
  change Reader.walk P read m a r = .ok d at walked
  change Bare.run P d U s = z at result
  change ReadBits.Valid ok (Replay.solveJob P read ⟨⟨m,a,r⟩,U,s⟩) h at valid
  change shell f (packet (TaskBits.job G b k L x ⟨m,a,r⟩) (setKey node U) (book G s) tape) =
    ReplyBits.response req enc (Replay.solveJob P read ⟨⟨m,a,r⟩,U,s⟩ h)
  cases m with
  | zero =>
    have stop : TaskBits.job G b k L x ⟨0,a,r⟩ = [] := by simp [TaskBits.job]
    rw [stop,shell_stop,empty_eq,Replay.solveJob]
    rfl
  | succ n =>
    by_cases small : r.small
    · have stop : TaskBits.job G b k L x ⟨n+1,a,r⟩ = [] := by simp [TaskBits.job,small]
      rw [stop,shell_stop,empty_eq,Replay.solveJob,ite_eq_left small]
      rfl
    obtain ⟨u,path⟩ := Compute.trackAt G b k L x good query a r reach small
    rw [TaskBits.job_eq path n small,shell_live]
    rw [Reader.walk,ite_eq_right small] at walked
    rw [Replay.solveJob,ite_eq_right small] at valid ⊢
    cases hit : read a r with
    | error i => rw [hit] at walked; contradiction
    | ok D =>
      have ready := page_ready path hit
      rw [hit] at walked valid
      dsimp only at walked
      cases scanOk : scan Blueprint.leaf
          (fun t => Reader.walk P read n (t::a) (D.request P t)) D.tickets with
      | error e => rw [scanOk] at walked; contradiction
      | ok pages =>
        rw [scanOk] at walked
        cases walked
        subst z
        have children := paid_children (n := n) cap reach small hit depth scanOk
        have impl := core (s := s) (n := n) full good budget last path ready children sub ne le
        exact impl.reply valid

theorem Core.uniform {b : ℕ} (hb : 0 < b) {f : Word → Word}
    (m : PolyComputes f) (core : Core b f) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] (G : Graph V) [DecidableRel G.hard],
      run (graph (Induced.name G) G) = labels G (Induced.solveOn G b hb) :=
  uniform_vertices b hb (shell_machine m) core.handler
end

end Polylog.Exact.LabelBits
