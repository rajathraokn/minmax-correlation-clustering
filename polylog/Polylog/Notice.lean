import Polylog.Attempt

/-! A failed read only has to add a single path to the journal. The
path is stored in reverse order so its successive tails are the parents.
There is no need to charge or commit successful sibling subtrees. -/
namespace Polylog.Work
open Finset

namespace Route
inductive Legal (A : Scale) : Route → Prop
  | root : Legal A []
  | down {a u} : Legal A a → Admissible A (frame A a) u → Legal A (u::a)
end Route

namespace Journal
variable (S : Journal)

def register : Route → Journal
  | [] => S
  | u::a => (register a).add a u

theorem register_root (a : Route) (m : [] ∈ S.routes) : [] ∈ (S.register a).routes := by
  induction a with
  | nil => exact m
  | cons u a ih => exact mem_insert_of_mem ih

theorem register_mem (a : Route) (m : [] ∈ S.routes) : a ∈ (S.register a).routes := by
  cases a with
  | nil => exact m
  | cons u a => exact mem_insert_self ..

theorem register_adds {A : Scale} {a : Route} (ok : Route.Legal A a) (m : [] ∈ S.routes) :
    Adds A S (S.register a) := by
  induction ok with
  | root => exact .none _
  | down _ good ih => exact .more ih (S.register_mem _ m) good

end Journal

structure Notice where
  route : Route
  level : ℕ
  reading : Reading

namespace Notice
variable (d : Notice) (A : Scale) (S : Journal)

def write :=
  (S.register d.route).record (Journal.report A d.route d.level d.reading)

structure Valid : Prop where
  path : Route.Legal A d.route
  index : d.level ≤ (Route.frame A d.route).m
  live : 0 < (Route.frame A d.route).s A d.level
  seen : (Route.frame A d.route).Seen A d.level d.reading
  advanced : Journal.Advanced A S d.route d.level d.reading

theorem root (mem : [] ∈ S.routes) : [] ∈ (d.write A S).routes :=
  S.register_root _ mem

theorem interrupted (h : d.Valid A S) (mem : [] ∈ S.routes) :
    Journal.Interrupted A S (d.write A S) :=
  .failed (S.register_adds h.path mem) (S.register_mem _ mem) h.index h.live h.seen h.advanced

end Notice
end Polylog.Work
