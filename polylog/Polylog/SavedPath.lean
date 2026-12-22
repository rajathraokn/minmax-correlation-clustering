import Polylog.BatchChild

/-! The recursive result has only one snapshot. A parent is unpacked
once to follow the next ticket, and the child is packed before return. -/
namespace Polylog.Fund.Track
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V) (x : RootPoint V)

abbrev At (a : Address V) (v : VisitAt (chooseScale G.verts.card b) (Machine.plan G b k)) :=
  Track G b k L x a v.1 v.2

structure Stored (a : Address V) where
  snap : Snapshot V
  ready : snap.data.Ready (chooseScale G.verts.card b) snap.request (Machine.plan G b k)
  track : At G b k L x a (snap.restore L ready)

variable {G b k L x} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

def record (snap : Snapshot V)
    (cert : ∃ z : Stored G b k L x a, z.snap = snap) : Stored G b k L x a := by
  have ready : snap.data.Ready (chooseScale G.verts.card b) snap.request
      (Machine.plan G b k) := by
    obtain ⟨z,rfl⟩ := cert
    exact z.ready
  refine ⟨snap,ready,?_⟩
  obtain ⟨z,rfl⟩ := cert
  exact z.track

theorem certificate (h : Track G b k L x a r u) :
    ∃ z : Stored G b k L x a, z.snap = u.snapshot := by
  have t : At G b k L x a (u.snapshot.restore L (u.snapshot_ready h.stopped)) := by
    rw [h.restored]
    exact h
  exact ⟨⟨_,_,t⟩,rfl⟩

def rootSnapshot (h : EventLog.Running G b k L x) : Snapshot V :=
  let m := (chooseScale G.verts.card b).meshSize
  let r := Store.root G b k x
  let entry (i : Fin (L.length+1)) : Packed.Entry V :=
    let fields := LP.result (LP.rootAnswer G (k / den G) L.seed.root m i)
    ⟨G.verts,Packed.point fields.1,Grid.value (G.verts ×ˢ G.verts) fields.2⟩
  ⟨[],G.verts,r.k,r.m,r.τ,⟨L.length,h.visit.data.tape.error,Array.ofFn entry,by simp⟩⟩

attribute [local irreducible] LP.Model.run LP.rootAnswer

set_option maxHeartbeats 600000 in
theorem rootSnapshot_eq (h : EventLog.Running G b k L x) :
    rootSnapshot h = h.visit.snapshot := rfl

def first (h : EventLog.Running G b k L x) : Stored G b k L x [] :=
  record (rootSnapshot h) (by rw [rootSnapshot_eq]; exact certificate (.root h))

def Stored.advance (z : Stored G b k L x a) (t : Ticket V)
    (p : existsAt G b k L x (t::a)) : Stored G b k L x (t::a) :=
  let v := z.snap.restore L z.ready
  let can := nextChild p z.track
  record (v.2.nextSnap L t can) (by
    obtain ⟨s,w,step⟩ := (show v.2.hasChild L t from can)
    have path : Track G b k L x a v.1 v.2 := z.track
    obtain ⟨y,e⟩ := certificate (.step path step)
    exact ⟨y,e.trans (step.nextSnap_eq can path.raw_constant).symm⟩)

theorem Stored.size (s : Stored G b k L x a) :
    s.snap.saved.cells ≤ (L.length+1)*((Fintype.card V)^2 + Fintype.card V + 1) := by
  have stop : s.snap.saved.N ≤ L.length := s.track.supported.loaded.1
  exact (Packed.cells_bound _).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ stop))

variable (G b k L x)
def walkStored : (a : Address V) → existsAt G b k L x a → Stored G b k L x a
  | [], p => first (init p)
  | t::a, p => (walkStored a (tail p)).advance t p

def getStored (a : Address V) (r : Request V) (p : ∃ u, Track G b k L x a r u) :
    {u // Track G b k L x a r u} := by
  let z := walkStored G b k L x a ⟨r,p⟩
  let v := z.snap.restore L z.ready
  have eq : v.1 = r := by
    obtain ⟨_,h⟩ := p
    exact (Sigma.mk.inj (unique z.track h)).1
  exact eq ▸ (⟨v.2,z.track⟩ : {u // Track G b k L x a v.1 u})

theorem getStored_eq (a : Address V) (r : Request V) (p : ∃ u, Track G b k L x a r u) :
    getStored G b k L x a r p = retrieve G b k L x a r p := by
  apply Subtype.ext
  exact eq_of_heq (Sigma.mk.inj (unique (getStored G b k L x a r p).property
    (retrieve G b k L x a r p).property)).2

theorem stored_agrees (a : Address V) (r : Request V) (p : ∃ u, Track G b k L x a r u) :
    Lookup.pick G b k L x a r = some (getStored G b k L x a r p).val := by
  rw [getStored_eq]
  exact agrees G b k L x a r p

end Polylog.Fund.Track
