import Polylog.WalkAt

/-! Inside one sweep, a route determines its ticket address. The
window digit combines the ordered pair's rank and the slot. The
baseline determines the rank list. The opponent list has no duplicates. -/
namespace Polylog.Anchor.Table
variable {V : Type} [DecidableEq V] {F : Scene V}

theorem pair_coords {c d : V} {i : Index F c} {j : Index F d}
    (eq : pair F c i = pair F d j) : c = d ∧ i.val = j.val := by
  have e : c = d := congrArg Prod.fst eq
  subst d
  have nd : (opponents F c).Nodup := List.nodup_dedup _
  have g : (opponents F c).get i = (opponents F c).get j := congrArg Prod.snd eq
  exact ⟨rfl,congrArg Fin.val (nd.get_inj_iff.mp g)⟩

end Polylog.Anchor.Table

namespace Polylog.Fund.Visit.Child
open Work Shared Sheet Anchor
variable {V : Type} [LinearOrder V] [Fintype V] {A : Scale} {P : Plan V}
    {L : EventLog V} {r s s' : Request V} {u : Visit A P r}
    {v : Visit A P s} {v' : Visit A P s'} {t t' : Ticket V}

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

theorem same_ticket (left : u.Child L t s v) (right : u.Child L t' s' v')
    (key : v.data.route = v'.data.route) : t = t' := by
  cases left with
  | @old j a path yes ns =>
    cases right with
    | @old k d path' yes' ns' =>
      have digit : oldDigit u.ready a = oldDigit u.ready d := congrArg Route.head key
      exact congrArg Ticket.old (congrArg Digit.level digit)
    | window d y paths good large =>
      have digit : oldDigit u.ready a = y.digit d := congrArg Route.head key
      have bad := congrArg Digit.branch digit
      simp [oldDigit,Window.digit,windowDigit,Digit.old,Digit.window] at bad
      exact (Nat.ne_of_gt (Nat.add_pos_left (Nat.zero_lt_succ 0) _) bad.symm).elim
  | @window j a x path yes ns =>
    cases right with
    | old d paths good large =>
      have digit : x.digit a = oldDigit u.ready d := congrArg Route.head key
      have bad := congrArg Digit.branch digit
      simp [oldDigit,Window.digit,windowDigit,Digit.old,Digit.window] at bad
    | @window k d y path' yes' ns' =>
      have digit : x.digit a = y.digit d := congrArg Route.head key
      have level : j = k := congrArg Digit.level digit
      subst k
      have branch := congrArg Digit.branch digit
      simp only [Window.digit,windowDigit,Digit.window] at branch
      obtain ⟨rank,slot⟩ := Digit.coordinates x.slot_lt y.slot_lt branch
      have pair := Table.pair_eq _ (u.ready.scene j a) (u.ready.scene j d)
        (x.pair a) (y.pair d) rfl rfl rank
      have coords := Table.pair_coords (F := (u.data.schedule A r).scene r j)
        (i := x.opponent) (j := y.opponent) pair
      have same := Window.unique coords.1 coords.2 slot
      subst y
      rfl

end Polylog.Fund.Visit.Child

namespace Polylog.Fund.Track
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}
    {a a' : Address V} {r s : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {v : Visit (chooseScale G.verts.card b) (Machine.plan G b k) s}

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

theorem route_injective (h : Track G b k L x a r u) (d : Track G b k L x a' s v)
    (key : u.data.route = v.data.route) : a = a' := by
  induction h generalizing a' s with
  | root =>
    cases d with
    | root => rfl
    | step _ c => exact (c.nonroot key.symm).elim
  | step h c ih =>
    cases d with
    | root => exact (c.nonroot key).elim
    | step d c' =>
      have prev := ih d (c.tail.symm.trans ((congrArg List.tail key).trans c'.tail))
      cases prev
      obtain ⟨rfl,he⟩ := Sigma.mk.inj (h.unique d)
      cases eq_of_heq he
      rw [c.same_ticket c' key]

end Polylog.Fund.Track
