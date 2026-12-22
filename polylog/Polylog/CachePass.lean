import Polylog.Traversal
import Polylog.Concrete
import Polylog.Attempt
import Polylog.Evolution

/-! Only the failing path is committed. A sweep reads a fixed cache
and produces either a finished package or one update. No earlier
successful sibling is needed by the update. -/
namespace Polylog.Fund
open Work Shared Shared.LP Polylog.Units
variable {V S E : Type}

abbrev RootPoint (V : Type) := (V × V → ℚ) × (V × V → ℚ)

structure Store (V S E : Type) where
  start : S
  inv : S → Prop
  log : S → Journal
  tree : S → Net V
  grid : ℕ
  read : S → RootPoint V → Reader V E
  commit : S → RootPoint V → Fault V E → S

namespace Store
variable (C : Store V S E) [LinearOrder V] [Fintype V] (G : Graph V)
    [DecidableRel G.hard] (b k : ℕ)

def root (x : RootPoint V) : Request V :=
  ⟨(Frame.first (chooseScale G.verts.card b)).k,(Machine.plan G b k).J,
    G.verts,fun u v => x.1 (u,v),1/2⟩

def pack (s : S) (a : Blueprint V) : Package V := ⟨C.tree s,C.grid,a⟩

def query (s : S) := (C.pack s .leaf).rootRun G k

def trace (s : S) (x : RootPoint V) :=
  let r := root G b k x
  Reader.walk (Machine.plan G b k) (C.read s x) r.k [] r

def step (s : S) : Package V ⊕ S :=
  match C.query G k s with
  | none => .inl (C.pack s .leaf)
  | some x =>
    match C.trace G b k s x with
    | .error e => .inr (C.commit s x e)
    | .ok a => .inl (C.pack s a)

def driver : Driver S (Package V) := ⟨C.step G b k,C.start,C.log,C.inv⟩

/-- All premises are local. A page is checked at a single reachable
request. A commit must work for a fault at the end of one such path. -/
structure Local : Prop where
  empty : C.log C.start = Journal.start
  init : C.inv C.start
  legal : ∀ s, C.inv s → Net.Legal G (k / den G) G.verts (C.tree s)
  page : ∀ s, C.inv s → ∀ x, C.query G k s = some x →
    ∀ a r, Reader.Reach (Machine.plan G b k) (C.read s x) (root G b k x) a r →
    ¬r.small → ∀ D, C.read s x a r = .ok D → D.Matches (Machine.plan G b k) r
  repair : ∀ s, C.inv s → ∀ x, C.query G k s = some x →
    ∀ e, Reader.Real (Machine.plan G b k) (C.read s x) (root G b k x) e →
      C.inv (C.commit s x e) ∧
        Journal.Interrupted (chooseScale G.verts.card b) (C.log s) (C.log (C.commit s x e))

attribute [local irreducible] Model.run Reader.walk
variable {C G b k} (h : C.Local G b k)
include h

theorem Local.outcome (pos : 0 < G.verts.card) {s} (hs : C.inv s)
    {x} (q : C.query G k s = some x) :
    Reader.outcome (Machine.plan G b k) (C.read s x) (root G b k x) (root G b k x)
      (C.trace G b k s x) := by
  apply Reader.Valid.complete
  exact ⟨(Frame.first_size (A := chooseScale G.verts.card b) pos rfl).1,h.page s hs x q⟩

theorem Local.pass (pos : 0 < G.verts.card) {s} (hs : C.inv s) :
    match C.step G b k s with
    | .inl D => D.Valid G b k
    | .inr t => C.inv t ∧
        Journal.Interrupted (chooseScale G.verts.card b) (C.log s) (C.log t) := by
  unfold step
  cases q : C.query G k s with
  | none =>
    refine ⟨h.legal s hs,?_⟩
    intro x y he
    change C.query G k s = some (x,y) at he
    rw [q] at he
    contradiction
  | some x =>
    dsimp only
    have result := h.outcome pos hs q
    cases t : C.trace G b k s x with
    | error e =>
      rw [t] at result
      exact h.repair s hs x q e result
    | ok a =>
      rw [t] at result
      refine ⟨h.legal s hs,?_⟩
      intro u v he
      change C.query G k s = some (u,v) at he
      rw [q] at he
      have eq := Option.some.inj he
      subst x
      exact result

theorem Local.checked (pos : 0 < G.verts.card) (hb : 0 < b) :
    (C.driver G b k).Valid (chooseScale G.verts.card b) (fun D => D.Valid G b k) := by
  refine ⟨choose_valid pos hb,h.empty,h.init,?_,?_⟩
  · intro s hs o eq
    have result := h.pass pos hs
    change C.step G b k s = .inl o at eq
    rw [eq] at result
    exact result
  · intro s hs t eq
    have result := h.pass pos hs
    change C.step G b k s = .inr t at eq
    rw [eq] at result
    exact result

end Store
end Polylog.Fund

