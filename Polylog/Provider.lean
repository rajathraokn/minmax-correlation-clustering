import Polylog.Prepare
import Polylog.Notice
import Polylog.Trial

/-! A provider supplies the retained forests and observations along
a path. Actual page construction, level selection, traversal, rejection
and the update to the proof journal are fixed operations. -/
namespace Polylog.Fund
open Work Shared Polylog.Units
variable {V S : Type} [LinearOrder V] [Fintype V]

structure Input (P : Plan V) (r : Request V) where
  schedule : Schedule V
  source : Schedule.Source schedule r P

structure Provider (S : Type) (P : Plan V) where
  initial : S
  inv : Journal → S → Prop
  forest : S → Net V
  grid : ℕ
  history : S → RootPoint V → Address V → (r : Request V) → Option (Input P r)
  update : S → RootPoint V → Fault V (Option ℕ) → Notice × S

namespace Provider
variable {P : Plan V} (D : Provider S P)

def read (s : S) (x : RootPoint V) : Reader V (Option ℕ) := fun path r =>
  match D.history s x path r with
  | none => .error none
  | some I =>
    match I.source.prepare with
    | .error j => .error (some j)
    | .ok M => .ok M

def store (A : Scale) : Store V (Journal × S) (Option ℕ) where
  start := (Journal.start,D.initial)
  inv z := [] ∈ z.1.routes ∧ D.inv z.1 z.2
  log := Prod.fst
  tree z := D.forest z.2
  grid := D.grid
  read z := D.read z.2
  commit z x e :=
    let next := D.update z.2 x e
    (next.1.write A z.1,next.2)

variable (G : Graph V) [DecidableRel G.hard] (b k : ℕ)

def atBudget (d : Provider S (Machine.plan G b k)) := d.store (chooseScale G.verts.card b)

variable (d : Provider S (Machine.plan G b k))

/-- The state invariant only has to be maintained after a genuine
infeasible joint LP at a reached node. -/
structure Valid : Prop where
  initial : d.inv Journal.start d.initial
  tree : ∀ J s, d.inv J s → Net.Legal G (k / den G) G.verts (d.forest s)
  supply : ∀ J s, d.inv J s → ∀ x, (atBudget G b k d).query G k (J,s) = some x →
    ∀ a r, Reader.Reach (Machine.plan G b k) (d.read s x) (Store.root G b k x) a r →
    ¬ r.small → ∃ I, d.history s x a r = some I ∧ I.source.Sound
  transfer : ∀ J s, d.inv J s → ∀ x, (atBudget G b k d).query G k (J,s) = some x →
    ∀ a r, Reader.Reach (Machine.plan G b k) (d.read s x) (Store.root G b k x) a r →
    ¬ r.small → ∀ I, d.history s x a r = some I → I.source.Sound →
    ∀ j, ∀ live : (I.schedule.series r).active j,
    (I.source.samples j).answer (I.source.base j) (I.source.scene_valid j live) = none →
      let next := d.update s x ⟨a,r,some j⟩
      let A := chooseScale G.verts.card b
      next.1.Valid A J ∧ d.inv (next.1.write A J) next.2

attribute [local irreducible] Shared.LP.Model.run Schedule.Source.prepare

theorem checked (ok : Valid G b k d) : (atBudget G b k d).Local G b k := by
  refine ⟨rfl,⟨by simp [atBudget,store,Journal.start],ok.initial⟩,
    fun z hz => ok.tree z.1 z.2 hz.2,?_,?_⟩
  · rintro ⟨J,s⟩ hs x q a r reach large M hit
    obtain ⟨I,got,sound⟩ := ok.supply J s hs.2 x q a r reach large
    change d.read s x a r = .ok M at hit
    rw [read,got] at hit
    cases e : I.source.prepare with
    | error j => simp [e] at hit
    | ok page =>
      simp only [e,Except.ok.injEq] at hit
      subst M
      exact sound.page e
  · rintro ⟨J,s⟩ hs x q ⟨a,r,reason⟩ ⟨reach,large,fail⟩
    obtain ⟨I,got,sound⟩ := ok.supply J s hs.2 x q a r reach large
    change d.read s x a r = .error reason at fail
    rw [read,got] at fail
    cases e : I.source.prepare with
    | ok page => simp [e] at fail
    | error j =>
      simp only [e,Except.error.injEq] at fail
      subst reason
      obtain ⟨live,none⟩ := sound.failed e
      obtain ⟨note,next⟩ := ok.transfer J s hs.2 x q a r reach large I got sound j live none
      let A := chooseScale G.verts.card b
      let t := d.update s x ⟨a,r,some j⟩
      exact ⟨⟨t.1.root A J hs.1,next⟩,t.1.interrupted A J note hs.1⟩

end Provider
end Polylog.Fund
