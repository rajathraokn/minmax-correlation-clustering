import Polylog.Consistency

namespace Polylog.Fund.Origin
open Shared Work Shared.LP Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) {D E : Origin V}

attribute [local irreducible] Model.run

theorem agree (le : D.N ≤ E.N) (same : ∀ i ≤ D.N, E.root i = D.root i) :
    (sheet G b k D).tape.Prefix (sheet G b k E).tape D.N E.N := by
  let m := (chooseScale G.verts.card b).meshSize
  have point (i : ℕ) (hi : i ≤ D.N) :
      rootAnswer G (k / den G) E.root m i = rootAnswer G (k / den G) D.root m i :=
    congrArg (fun T => (mainModel G (k / den G) T).run m) (same i hi)
  refine ⟨⟨le,fun _ _ => rfl,?_,?_⟩,Nat.add_comm _ _⟩
  · intro i hi
    exact congrArg (fun a => (result a).1) (point i hi)
  · intro i hi
    exact congrArg (fun a => Grid.value (G.verts ×ˢ G.verts) (result a).2) (point i hi)

theorem earlier (L : EventLog V) {i : ℕ} (hi : i ≤ L.length) :
    (sheet G b k (L.past i).seed).tape.Prefix (sheet G b k L.seed).tape i L.length := by
  have n : (L.past i).seed.N = i := L.past_length hi
  have p := agree G b k (D := (L.past i).seed) (E := L.seed) (n.le.trans hi)
    (fun _ le => (L.past_read (le.trans n.le) none).symm)
  rw [n] at p
  exact p

end Polylog.Fund.Origin

/-! The global condition reduces to comparing a *single* child step.
The two parent requests need not be equal and the paths of tickets
need not coincide. The encoded route is what identifies the epochs. -/
namespace Polylog.Fund.Visit
open Work Shared Sheet
variable {V : Type} [LinearOrder V] {A : Scale} {P : Plan V}
    {r s : Request V} {u : Visit A P r} {v : Visit A P s}

structure Earlier (L : EventLog V) (i : ℕ) (u : Visit A P r) (v : Visit A P s) : Prop where
  time : i ≤ L.length
  first : u.Supported (L.past i)
  second : v.Supported L
  route : u.data.route = v.data.route
  width : r.τ = s.τ
  tape : u.data.tape.Prefix v.data.tape i L.length

variable [Fintype V] {L : EventLog V} {t : Ticket V}

theorem Child.tail (c : u.Child L t s v) : v.data.route.tail = u.data.route := by
  cases c <;> rfl

theorem Child.nonroot (c : u.Child L t s v) : v.data.route ≠ [] := by
  cases c <;> exact List.cons_ne_nil _ _

def Preserves (A : Scale) (P : Plan V) :=
  ∀ {L : EventLog V} {i r s u v}, Earlier (A := A) (P := P) (r := r) (s := s) L i u v →
    ∀ {t t' r' s' u' v'}, u.Child (L.past i) t r' u' → v.Child L t' s' v' →
      u'.data.route = v'.data.route →
        r'.τ = s'.τ ∧ u'.data.tape.Prefix v'.data.tape i L.length

end Polylog.Fund.Visit
namespace Polylog.Fund
open Work Shared
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ}

theorem stable_of_preserves
    (step : Visit.Preserves (chooseScale G.verts.card b) (Machine.plan G b k)) :
    StableRoutes G b k := by
  intro L i hi x a r u h
  induction h with
  | root run =>
    intro y c s v now key
    cases now with
    | root _ => exact ⟨rfl,Origin.earlier G b k L hi⟩
    | step _ child => exact (child.nonroot key.symm).elim
  | step prior child ih =>
    intro y c s v now key
    cases now with
    | root _ => exact (child.nonroot key).elim
    | step later next =>
      have parent := child.tail.symm.trans ((congrArg List.tail key).trans next.tail)
      obtain ⟨width,tape⟩ := ih y _ _ _ later parent
      exact step ⟨hi,prior.supported,later.supported,parent,width,tape⟩ child next key

end Polylog.Fund
