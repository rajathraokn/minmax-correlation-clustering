import Polylog.Children
import Polylog.Saved

/-! A ticket names one old child or one padded window. The constructors
compute their histories and reload all nets from the same event log. -/
namespace Polylog.Fund.Visit
open Shared Work Anchor Sheet Finset
variable {V : Type} [LinearOrder V] [Fintype V] {A : Scale} {P : Plan V}
    {r : Request V} (u : Visit A P r) (L : EventLog V)

inductive Child : Ticket V → (s : Request V) → Visit A P s → Prop
  | old {j : ℕ} (a : u.data.active A r j) (paths : Paths u.ready)
      (yes : success u.ready a) (ns : ¬ (oldNeed u.ready a).small) :
      Child (.old j) (oldNeed u.ready a)
        ((u.oldChild a (fun _ _ _ => .empty) paths yes ns).reload L)
  | window {j : ℕ} (a : u.data.active A r j) (x : Window u.ready j)
      (paths : Paths u.ready) (yes : success u.ready a) (ns : ¬ (x.need a).small) :
      Child (.window j x.center x.opponent.val x.index) (x.need a)
        ((x.childVisit a paths yes ns (fun _ _ _ => .empty)).reload L)

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

theorem descend (paths : Paths u.ready) {M : Page V}
    (ok : (source u.ready).prepare = .ok M) {t : Ticket V} (m : t ∈ M.tickets)
    (ns : ¬ (M.request P t).small) :
    ∃ v, u.Child L t (M.request P t) v := by
  obtain ⟨f,rfl,tables⟩ := prepared u.ready ok
  let M := (u.data.schedule A r).page r f
  obtain ⟨j,a,mem⟩ := (M.at_iff t).mp m
  have act : u.data.active A r j := a
  unfold Page.ticketsAt at mem
  rcases List.mem_append.mp mem with old|fresh
  · split at old
    · obtain rfl := List.mem_singleton.mp old
      obtain ⟨yes,e⟩ := old_request u.ready ok act
      rw [e] at ns ⊢
      exact ⟨_,.old act paths yes ns⟩
    · simp at old
  · obtain ⟨c,mc,mt⟩ := List.mem_flatMap.mp fresh
    obtain ⟨enrolled,size⟩ := of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp mc)).2
    obtain ⟨i,slot,_,rfl⟩ := (M.windows_iff j c t).mp mt
    change ((M.T.F j).localSet c).card ≤ (f j).s at size
    change i.2 < ((f j).bank (M.T.F j) c).count at slot
    rw [(tables j act).2] at size slot
    let x : Window u.ready j := ⟨c,i.1,i.2,enrolled,size,slot⟩
    obtain ⟨yes,e⟩ := window_request u.ready ok act x
    change ¬ (M.request P (.window j x.center x.opponent.val x.index)).small at ns
    change ∃ v, u.Child L (.window j x.center x.opponent.val x.index)
      (M.request P (.window j x.center x.opponent.val x.index)) v
    rw [e] at ns ⊢
    exact ⟨_,.window act x paths yes ns⟩

end Polylog.Fund.Visit

namespace Polylog.Fund.Visit
open Shared Work Sheet Finset
variable {V : Type} [LinearOrder V] {A : Scale} {P : Plan V}
    {r : Request V} (u : Visit A P r) (L : EventLog V)

structure Supported : Prop where
  loc : u.Located L
  loaded : Loaded u.ready L
  replay : u.data.nets = Sheet.replay u.ready L
  grow : r.Y ⊆ u.domain
  legal : Net.Legal P.G P.B u.domain u.tree
  current : u.tree.model P.G P.B u.domain 1 r.d

variable {u L}

theorem Supported.local_visit (p : u.Supported L) {J : Shelf V} (paths : Paths u.ready)
    (link : J.Follows u) : u.Local J :=
  ⟨paths,p.grow,p.legal,p.current,link⟩

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

theorem Child.supported [Fintype V] {t : Ticket V} {s : Request V} {v : Visit A P s}
    (c : u.Child L t s v) (p : u.Supported L) : v.Supported L := by
  cases c with
  | old a paths yes ns =>
    exact ⟨reload_located _ (u.old_located a _ paths yes ns p.loc),
      u.old_loaded a _ paths yes ns p.loaded,rfl,(old_inside u.ready a).trans p.grow,
      p.legal,p.current⟩
  | window a x paths yes ns =>
    exact ⟨reload_located _ (x.located a paths yes ns _ p.loaded),
      x.loaded a paths yes ns _ p.loaded,rfl,x.inside a paths,
      (x.supplied a paths yes).1,(x.supplied a paths yes).2⟩

end Polylog.Fund.Visit
namespace Polylog.Fund.EventLog
open Work Shared
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}
theorem Running.supported (h : Running G b k L x) : h.visit.Supported L := by
  have v := h.live.start (fun _ _ _ => rfl)
  exact ⟨h.located,h.loaded,rfl,Finset.Subset.refl _,v.legal,v.current⟩
end Polylog.Fund.EventLog
