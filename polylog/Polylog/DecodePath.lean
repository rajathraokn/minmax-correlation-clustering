import Polylog.DecodeChild

/-! No search over visits. Reconstruct the parent, decode the first
ticket, then transport along the unique equality of requests. -/
namespace Polylog.Fund.Track
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}
    {a : Address V} {r s : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {v : Visit (chooseScale G.verts.card b) (Machine.plan G b k) s}

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

theorem unique (h : Track G b k L x a r u) (d : Track G b k L x a s v) :
    (⟨r,u⟩ : VisitAt _ _) = ⟨s,v⟩ := by
  induction h generalizing s with
  | root => cases d; rfl
  | step h c ih =>
    cases d with
    | step d c' =>
      obtain ⟨rfl,he⟩ := Sigma.mk.inj (ih d)
      cases eq_of_heq he
      exact c.unique c' rfl

variable (G b k L x)

def existsAt (a : Address V) := ∃ r u, Track G b k L x a r u

variable {G b k L x} {t : Ticket V}

theorem init (p : existsAt G b k L x []) : EventLog.Running G b k L x := by
  obtain ⟨_,_,h⟩ := p
  cases h with
  | root run => exact run

theorem tail (p : existsAt G b k L x (t::a)) : existsAt G b k L x a := by
  obtain ⟨_,_,h⟩ := p
  cases h with
  | step d _ => exact ⟨_,_,d⟩

theorem nextChild (p : existsAt G b k L x (t::a))
    (h : Track G b k L x a r u) : u.hasChild L t := by
  obtain ⟨_,_,w⟩ := p
  cases w with
  | step d c =>
    obtain ⟨rfl,he⟩ := Sigma.mk.inj (unique h d)
    cases eq_of_heq he
    exact ⟨_,_,c⟩

variable (G b k L x)

def follow : (a : Address V) → existsAt G b k L x a →
    {z : VisitAt (chooseScale G.verts.card b) (Machine.plan G b k) // Track G b k L x a z.1 z.2}
  | [], p => ⟨⟨_, (init p).visit⟩,.root (init p)⟩
  | t::a, p =>
    let z := follow a (tail p)
    let w := z.val.2.descendAt L t (nextChild p z.property)
    ⟨w.val,.step z.property w.property⟩

def retrieve (a : Address V) (r : Request V) (p : ∃ u, Track G b k L x a r u) :
    {u // Track G b k L x a r u} := by
  let z := follow G b k L x a ⟨r,p⟩
  have eq : z.val.1 = r := by
    obtain ⟨_,h⟩ := p
    exact (Sigma.mk.inj (unique z.property h)).1
  exact eq ▸ (⟨z.val.2,z.property⟩ : {u // Track G b k L x a z.val.1 u})

theorem agrees (a : Address V) (r : Request V) (p : ∃ u, Track G b k L x a r u) :
    Lookup.pick G b k L x a r = some (retrieve G b k L x a r p).val := by
  let z := retrieve G b k L x a r p
  obtain ⟨v,hit,h⟩ := Lookup.picks z.property
  have e := eq_of_heq (Sigma.mk.inj (unique h z.property)).2
  exact hit.trans (congrArg some e)

end Polylog.Fund.Track
