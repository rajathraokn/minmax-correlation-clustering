import Polylog.Route

/-! The cache invariant can be proved by checking one address
insertion at a time. Old entries survive every change of epoch. -/
namespace Polylog.Work
open Finset
namespace Scale
def tags (A : Scale) := ((2^(2*A.L))^(A.ν+150))^8
def rootSize (A : Scale) := (Frame.first A).D A
def fuel (A : Scale) := limit A.H A.cost A.rootSize A.tags + 1
end Scale

structure Journal where
  routes : Finset Route
  failures : Finset (Key Route)

namespace Journal
def start : Journal := ⟨{[]},∅⟩
variable (A : Scale) (S : Journal)
def archive : Archive Route := ⟨Route.store A S.routes,S.failures⟩
def add (a : Route) (u : Digit) : Journal := ⟨insert (u :: a) S.routes,S.failures⟩
def report (a : Route) (j : ℕ) (r : Reading) : Key Route :=
  (a,j,(Route.frame A a).index A j r)
def record (k : Key Route) : Journal := ⟨S.routes,insert k S.failures⟩

structure Valid : Prop where
  closed : Route.Closed A S.routes
  keys : ∀ t ∈ S.failures, t.1 ∈ S.routes ∧ t.2.1 < A.H ∧ t.2.2 < A.tags

variable {A S} {a : Route} {u : Digit} {j : ℕ} {r : Reading}

theorem init (p : A.Valid) : start.Valid A := by
  refine ⟨⟨p,by simp [start],?_⟩,by simp [start]⟩
  intro u a mem
  simp [start] at mem

variable (p : S.Valid A)
include p

theorem Valid.bounded : (S.archive A).Valid A.H A.cost A.rootSize A.tags :=
  ⟨p.closed.cache,le_rfl,p.keys⟩

theorem Valid.extend (mem : a ∈ S.routes) (ok : Route.Admissible A (Route.frame A a) u) :
    (S.add a u).Valid A := by
  refine ⟨⟨p.closed.scale,mem_insert_of_mem p.closed.root,?_⟩,?_⟩
  · intro v b hv
    rcases mem_insert.mp hv with eq|old
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨mem_insert_of_mem mem,ok⟩
    · obtain ⟨m,e⟩ := p.closed.step v b old
      exact ⟨mem_insert_of_mem m,e⟩
  · intro t ht
    have old := p.keys t ht
    exact ⟨mem_insert_of_mem old.1,old.2⟩

theorem Valid.reject (mem : a ∈ S.routes) (le : j ≤ (Route.frame A a).m)
    (live : 0 < (Route.frame A a).s A j) (seen : (Route.frame A a).Seen A j r) :
    (S.record (report A a j r)).Valid A := by
  have v := p.closed.valid mem
  refine ⟨p.closed,?_⟩
  intro t ht
  rcases mem_insert.mp ht with eq|old
  · subst t
    refine ⟨mem,lt_of_le_of_lt (le.trans v.depth) v.params.levels,?_⟩
    have bound := (Frame.pos_iff.mp live).trans v.bound
    apply (Frame.index_lt v seen).trans_le
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide : 0 < 2) bound) _) _
  · exact p.keys _ old

end Journal
end Polylog.Work
