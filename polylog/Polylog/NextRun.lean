import Polylog.DigitRun

/-! Only the route, radius and tape change when taking a ticket. The graph, rational budget and journal stay fixed. -/

namespace Polylog.Exact.NextBits
open Compile Shared.LP Work Fund Fund.Sheet Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node)
open WordList.Fold
open Fund.Packed (axes bufferWord capture)
open LevelBits (initial initial_eq initial_machine vectorWord)
open VisitBits (desc)
open DigitBits (digit digit_machine digit_old digit_window)
open TinyBits (radius radius_machine radius_old radius_window)
open BindBits (dispatch dispatch_machine dispatch_old dispatch_window ticket)
attribute [local irreducible] Model.run jointAnswer Samples.offset
attribute [local instance] OldBits.planHard

section
def replace (w d z buf : Word) :=
  let env := items w
  let path := WordList.cons d (accum env)
  pack (pack (items env) (context env) path) (pairBits (z,buf)) (accum w)

noncomputable def replace_machine {a b c e : Word → Word}
    (w : PolyComputes a) (d : PolyComputes b) (z : PolyComputes c) (buf : PolyComputes e) :
    PolyComputes (fun x => replace (a x) (b x) (c x) (e x)) :=
  let env := after w items_computes
  let path := WordList.cons_computes d (after env accum_computes)
  let header := pack_computes (after env items_computes) (after env context_computes) path
  pack_computes header (z.pair buf) (after w accum_computes)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem replace_eq (L : EventLog V) (d : Digit) {s : Request V}
    (v : Visit (chooseScale G.verts.card b) (Machine.plan G b k) s)
    (step : v.data.route = d :: u.data.route) :
    replace (desc L u) (EventBits.digit d) (BinaryRational.encode s.τ)
      (bufferWord (capture v.data.tape)) = desc L v := by
  simp only [replace,desc,items_pack,context_pack,accum_pack,step,EventBits.route,
    listKey,List.map_cons,WordList.encode]
end

/-! Both kinds of legal transition use precisely one parent level report. The resulting word denotes the child reloaded from the same journal. -/

section
noncomputable def rebuild (b : ℕ) (w arg data t : Word) :=
  replace w (digit b arg data t) (radius arg t) (dispatch b arg data t)

noncomputable def rebuild_machine (b : ℕ) (hb : 0 < b) {e f g i : Word → Word}
    (w : PolyComputes e) (arg : PolyComputes f) (data : PolyComputes g) (t : PolyComputes i) :
    PolyComputes (fun x => rebuild b (e x) (f x) (g x) (i x)) :=
  replace_machine w (digit_machine b hb arg data t) (radius_machine arg t)
    (dispatch_machine b hb arg data t)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

attribute [local irreducible] replace desc BinaryRational.encode bufferWord EventBits.digit in
theorem rebuild_eq (hb : 0 < b) (all : G.verts = Finset.univ) (L : EventLog V) {t : Ticket V}
    {s : Request V} {v : Visit (chooseScale G.verts.card b) (Machine.plan G b k) s}
    (edge : u.Child L t s v) (a : u.data.active (chooseScale G.verts.card b) r (Page.level t)) :
    rebuild b (desc L u) (QueryBits.input L u (Page.level t)) (FeeBits.report u.ready a)
      (EmitBits.code t) = desc L v := by
  cases edge with
  | @old j live paths yes ns =>
    change rebuild b (desc L u) (QueryBits.input L u j) (FeeBits.report u.ready live)
      (EmitBits.code (Ticket.old (V := V) j)) = _
    rw [rebuild,digit_old all L j live,radius_old L j live,dispatch_old all L j live]
    exact replace_eq (u := u) L (oldDigit u.ready live)
      ((u.oldChild live (fun _ _ _ => .empty) paths yes ns).reload L) rfl
  | @window j live w paths yes ns =>
    let arg := QueryBits.input L u j
    let data := FeeBits.report u.ready live
    change rebuild b (desc L u) arg data (ticket w) = _
    dsimp only [arg,data]
    rw [rebuild,digit_window all L j live w,radius_window L j live w,
      dispatch_window hb all L j live w]
    exact replace_eq (u := u) L (w.digit live)
      ((w.childVisit live paths yes ns (fun _ _ _ => .empty)).reload L) rfl
end

/-! For fixed b a polynomial map takes a parent descriptor and a ticket to the entire child descriptor. The same map works at every depth and for every graph. -/

section
noncomputable def child (b : ℕ) (run : Word → Word) (x : Word) :=
  let w := VisitBits.select b x
  let arg := extractPrefix w
  rebuild b (extractPrefix x) arg (run arg) (discardPrefix w)

noncomputable def child_machine (b : ℕ) (hb : 0 < b) {run : Word → Word} (m : PolyComputes run) :
    PolyComputes (child b run) :=
  let w := VisitBits.select_machine b hb
  let arg := first w
  rebuild_machine b hb extractPrefix_computes arg (after arg m) (second w)

theorem uniform_child (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      ∀ {t : Ticket V} {s : Request V}
        {v : Visit (chooseScale G.verts.card b) (Machine.plan G b k) s}, u.Child L t s v →
        run (pairBits (desc L u,EmitBits.code t)) = desc L v := by
  obtain ⟨run,⟨m⟩,ok⟩ := QueryBits.uniform_queries b hb
  refine ⟨child b run,⟨child_machine b hb m⟩,?_⟩
  intro V ord ft G rel k L x a r u full valid path t s v edge
  have live : u.data.active (chooseScale G.verts.card b) r (Page.level t) := by
    cases edge with
    | old a => exact a
    | window a => exact a
  dsimp only [child]
  simp only [VisitBits.select_eq hb L live,extractPrefix_pairBits,discardPrefix_pairBits,
    ok full valid path _ live]
  exact rebuild_eq hb full L edge live
end

end Polylog.Exact.NextBits
