import Polylog.Visit
import Polylog.Upper

/-! A cache implementation handles retrieval and persistence. It is
given the replacement forest to store after a failed visit. -/
namespace Polylog.Fund
open Work Shared Polylog.Units
variable {V S : Type} [LinearOrder V]

structure Registry (S : Type) (A : Scale) (P : Plan V) where
  start : S
  inv : Journal → S → Prop
  tree : S → Net V
  lookup : S → RootPoint V → Address V → (r : Request V) → Option (Visit A P r)
  save : S → RootPoint V → Address V → (r : Request V) → Visit A P r → ℕ → Net V → S

namespace Registry
variable {A : Scale} {P : Plan V} (D : Registry S A P)

def put (s : S) (x : RootPoint V) (a : Address V) (r : Request V)
    (u : Visit A P r) (j : ℕ) := D.save s x a r u j (u.patch j)

def update (s : S) (x : RootPoint V) (e : Fault V (Option ℕ)) : Notice × S :=
  match D.lookup s x e.atPath e.need with
  | none => (⟨[],0,⟨0,0,0,0⟩⟩,s)
  | some u =>
    let j := e.reason.getD 0
    (u.note j,D.put s x e.atPath e.need u j)

variable [Fintype V]

def provider : Provider S P where
  initial := D.start
  inv := D.inv
  forest := D.tree
  grid := A.meshSize
  history s x a r := (D.lookup s x a r).map (fun u => Sheet.input u.ready)
  update := D.update

variable (G : Graph V) [DecidableRel G.hard] (b k : ℕ)
    (d : Registry S (chooseScale G.verts.card b) (Machine.plan G b k))

def reached (J : Journal) (s : S) (x : RootPoint V) (a : Address V) (r : Request V) :=
  d.inv J s ∧ (Provider.atBudget G b k d.provider).query G k (J,s) = some x ∧
  Reader.Reach (Machine.plan G b k) (d.provider.read s x) (Store.root G b k x) a r ∧ ¬r.small

structure Valid : Prop where
  initial : d.inv Journal.start d.start
  root : ∀ J s, d.inv J s → Net.Legal G (k / den G) G.verts (d.tree s)
  visit : ∀ J s x a r, reached G b k d J s x a r →
    ∃ u, d.lookup s x a r = some u ∧ u.Valid J
  persist : ∀ J s x a r, reached G b k d J s x a r →
    ∀ u, d.lookup s x a r = some u → u.Valid J → ∀ j, u.blocked j → u.Repaired J j →
      d.inv ((u.note j).write (chooseScale G.verts.card b) J) (d.put s x a r u j)

attribute [local irreducible] Shared.LP.Model.run Sheet.selected Schedule.Source.prepare

theorem checked (ok : Valid G b k d) : Provider.Valid G b k d.provider := by
  refine ⟨ok.initial,ok.root,?_,?_⟩
  · intro J s hs x q a r path large
    obtain ⟨u,hit,v⟩ := ok.visit J s x a r ⟨hs,q,path,large⟩
    refine ⟨Sheet.input u.ready,?_,u.ready.sound v.paths⟩
    exact congrArg (Option.map (fun y : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r => Sheet.input y.ready)) hit
  · intro J s hs x q a r path large I eq _ j live no
    have rq : reached G b k d J s x a r := ⟨hs,q,path,large⟩
    obtain ⟨u,hit,v⟩ := ok.visit J s x a r rq
    have get : d.provider.history s x a r = some (Sheet.input u.ready) :=
      congrArg (Option.map (fun y : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r => Sheet.input y.ready)) hit
    obtain rfl := Option.some.inj (get.symm.trans eq)
    have bad : u.blocked j := ⟨live,u.ready.failed live no⟩
    obtain ⟨note,fix⟩ := v.repair bad
    have done := ok.persist J s x a r rq u hit v j bad fix
    have write : d.provider.update s x ⟨a,r,some j⟩ =
        (u.note j,d.put s x a r u j) := by
      change d.update s x ⟨a,r,some j⟩ = _
      unfold update
      dsimp only
      rw [hit]
      rfl
    rw [write]
    exact ⟨note,done⟩

omit [DecidableRel G.hard] in
theorem approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (H : Graph V) [DecidableRel H.hard]
      (c : ∀ k, Registry S (chooseScale H.verts.card b) (Machine.plan H b k)),
      (0 < H.verts.card → ∀ k, Valid H b k (c k)) → (∃ g, H.feasible g) →
      ∃ f g, Store.solve H b (fun k => Provider.atBudget H b k (c k).provider) = some f ∧
        H.feasible f ∧ optimum H g ∧
        (worst H f : ℝ) ≤ 2^98 * (Graph.level H.verts.card : ℝ)^(3+ε) * (worst H g : ℝ) := by
  obtain ⟨e,pos,ratio⟩ := Provider.approximation (V := V) (S := S) ε he
  exact ⟨e,pos,fun H _ c v => ratio H _ (fun n k => checked H e k (c k) (v n k))⟩

end Registry
end Polylog.Fund
