import Polylog.Picking

/-! A changed old stamp is the only way the old epoch can reset.
The starting stamp subtracted by the route encoding is the same at
both visits, and is bounded above by each final stamp. -/
namespace Polylog.Work.Frame
open Motion
variable {A : Scale} {F : Frame} {j : ℕ} {r s : Reading}

theorem stamp_eq (p : F.Valid A) (v : F.Seen A j r) (w : F.Seen A j s)
    (start : s.start = r.start) (z : s.z = r.z) (key : F.index A j r = F.index A j s) :
    stamp (allowance (F.b A j) s.z A.L) (F.b A j) s.now s.size =
    stamp (allowance (F.b A j) r.z A.L) (F.b A j) r.now r.size := by
  apply le_antisymm
  · apply le_of_not_gt
    intro lt
    rw [z] at lt
    exact (index_strict p v start z lt).ne key
  · apply le_of_not_gt
    intro lt
    rw [← z] at lt
    exact (index_strict p w start.symm z.symm lt).ne key.symm

end Polylog.Work.Frame

namespace Polylog.Fund.Tape
open Motion
variable {V : Type} {t u : Tape V} {n m : ℕ}

structure Prefix (t u : Tape V) (n m : ℕ) : Prop extends t.Continues u where
  elapsed : n + u.N = m + t.N

namespace Prefix
variable (h : t.Prefix u n m)
include h

theorem cut {a : ℕ} (le : a ≤ t.N) : (t.cut a).Prefix (u.cut a) n m := by
  have large := h.length
  have elapsed := h.elapsed
  have bound : ∀ i ≤ (t.cut a).N, a+i ≤ t.N := by
    intro i hi
    change i ≤ t.N-a at hi
    omega
  refine ⟨⟨Nat.sub_le_sub_right large _,fun i hi => h.sets _ (bound i hi),
    fun i hi => h.values _ (bound i hi),fun i hi => h.clocks _ (bound i hi)⟩,?_⟩
  change n + (u.N-a) = m + (t.N-a)
  omega

theorem epoch {b L : ℕ} {z : ℚ}
    (eq : tag u.clock u.Y b z L u.N = tag t.clock t.Y b z L t.N) :
    (t.epoch b z L).Prefix (u.epoch b z L) n m := by
  have e : u.start b z L = t.start b z L := by
    apply recent_same _ _ h.length _ eq
    intro i hi
    rw [tag,tag,h.clocks i hi,h.sets i hi]
  unfold Tape.epoch
  rw [e]
  exact h.cut (t.start_le b z L)

theorem position (bound : u.N ≤ m) : m-u.N ≤ n ∧ t.N = n-(m-u.N) := by
  have elapsed := h.elapsed
  omega

end Prefix
end Polylog.Fund.Tape

namespace Polylog.Fund.Sheet
open Shared Work Motion
variable {V : Type} [LinearOrder V] {A : Scale} {P : Plan V}
    {r s : Request V} {D E : Sheet V} {n m j : ℕ}

theorem epoch_prefix (h : D.Ready A r P) (h' : E.Ready A s P)
    (act : D.active A r j) (act' : E.active A s j)
    (key : D.route = E.route) (rad : r.τ = s.τ) (p : D.tape.Prefix E.tape n m)
    (idx : (D.frame A).index A j (D.reading r j) = (E.frame A).index A j (E.reading s j)) :
    (D.view A r j).Prefix (E.view A s j) n m := by
  have frame : D.frame A = E.frame A := congrArg (Route.frame A) key
  have w := h'.seen act'
  rw [← frame] at w idx
  have width : widthAt s j = widthAt r j := by rw [widthAt,widthAt,rad]
  have eq := Frame.stamp_eq h.align.params (h.seen act) w (p.clocks 0 (Nat.zero_le _)) width idx
  unfold view
  rw [← frame,width]
  apply p.epoch
  unfold reading at eq
  dsimp only at eq
  rw [width] at eq
  exact eq

end Polylog.Fund.Sheet

namespace Polylog.Fund
open Shared Work Sheet Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ)

/-- The comparison needed across visits is confined to two copies of
the same route. It does not mention feasibility or the journal. -/
def StableRoutes :=
  ∀ (L : EventLog V) (i : ℕ), i ≤ L.length →
    ∀ x a r u, Track G b k (L.past i) x a r u →
    ∀ y c s v, Track G b k L y c s v → u.data.route = v.data.route →
      r.τ = s.τ ∧ u.data.tape.Prefix v.data.tape i L.length

namespace Track
variable {G b k} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (h : Track G b k L x a r u) (stable : StableRoutes G b k)
include h stable

/-- All slots and all inner epochs using a supplier agree on the
domain of every write. Only the parent and outer epoch matter here. -/
theorem aligned {j : ℕ} (act : u.data.active (chooseScale G.verts.card b) r j) (q : ℕ) :
    let A := chooseScale G.verts.card b
    let key : Owner := some (u.data.route,j,(u.data.frame A).index A j (u.data.reading r j),q)
    Lookup.Aligned G b k (Lookup.pick G b k) L key
      (L.length-(u.data.view A r j).N) (u.data.view A r j).Y := by
  intro A key i hi Y wr
  obtain ⟨_,z,_,_,_,_,_,_,hit,_,_,_,owner,dom,_⟩ := wr
  obtain ⟨a',r',w,prior,route,active,index,domain⟩ := (Lookup.picked hit).parent owner
  obtain ⟨rad,tape⟩ := stable L i hi.le z a' r' w prior x a r u h route
  have seg := epoch_prefix w.ready u.ready active act route rad tape index
  have le : (u.data.view A r j).N ≤ u.data.tape.N := Nat.sub_le ..
  obtain ⟨time,offset⟩ := seg.position (le.trans h.supported.loaded.1)
  refine ⟨time,?_⟩
  rw [← offset,seg.sets _ le_rfl]
  exact (dom.symm.trans domain).trans (w.ready.current j active).last.symm

theorem paths {J : Shelf V} (gen : Lookup.Generated G b k (Lookup.pick G b k) J L) :
    Paths u.ready := by
  have loaded := h.supported
  have eq : Sheet.reload u.ready L = u.data := by
    unfold Sheet.reload
    rw [← loaded.replay]
  have proof := reload_paths u.ready L gen rfl rfl loaded.loaded.1
    (fun _ a q => h.aligned stable a (((base u.ready _).pairOrder
      ((u.data.schedule _ r).scene r _)).idxOf q))
  exact (show ∀ (D : Sheet V) (p : D.Ready (chooseScale G.verts.card b) r (Machine.plan G b k)),
    D = u.data → Paths p → Paths u.ready from by
      intro D p e hp
      subst D
      exact hp) _ _ eq proof

end Track
end Polylog.Fund
