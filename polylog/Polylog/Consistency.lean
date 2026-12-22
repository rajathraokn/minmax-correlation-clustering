import Polylog.Aligned

namespace Polylog.Fund.Lookup
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {J : Shelf V} {L : EventLog V}
    (h : Generated G b k (pick G b k) J L)
include h

theorem Generated.previous {a : Route} {j : ℕ} {v : Receipt V} (get : J (a,j) = some v) :
    ∃ i < L.length, ∃ x c u, Track G b k (L.past i) x c v.need u ∧
      u.data = v.data ∧ u.data.route = a := by
  induction h with
  | start => contradiction
  | @next K R x addr r u t prev req hit valid loc fail step ih =>
    by_cases same : (a,j) = (u.data.route,t)
    · rw [Shelf.store,same,Function.update_self] at get
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      cases Option.some.inj get
      refine ⟨R.length,Nat.lt_succ_self _,x,addr,u,?_,rfl,rfl⟩
      rw [EventLog.past_save _ _ _ le_rfl,EventLog.past,Nat.sub_self,List.drop_zero]
      exact picked hit
    · rw [Shelf.store,Function.update_of_ne same] at get
      obtain ⟨i,hi,x,c,z,p,e,f⟩ := ih get
      refine ⟨i,Nat.lt_succ_of_lt hi,x,c,z,?_,e,f⟩
      rw [EventLog.past_save _ _ _ hi.le]
      exact p

end Polylog.Fund.Lookup

/-! Recover the strengthening part of a receipt from the identified
supplier. An arbitrary number of other tickets may have intervened. -/
namespace Polylog.Fund.Lookup
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {d : Lookup (chooseScale G.verts.card b) (Machine.plan G b k)}
    {J : Shelf V} {L : EventLog V}

theorem root_aligned : Aligned G b k d L none 0 (fun _ => G.verts) := by
  intro i _ Y wr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,loc,_,own,dom,_⟩ := wr
  exact ⟨Nat.zero_le _,dom.symm.trans (loc.domain own)⟩

theorem Generated.compare (h : Generated G b k d J L) {key : Owner} {s N i : ℕ}
    {D : ℕ → Finset V} {Y : Finset V} {T : Net V}
    (ok : Aligned G b k d L key s D) (time : s+N = L.length)
    (growth : ∀ t < N, D t ⊆ D (t+1)) (hi : i < L.length)
    (w : Writes G b k d L i key Y)
    (eq : L.past (i+1) = (L.past i).save key T) :
    Net.Step G (k / den G) Y T (D N) (L.latest key) := by
  obtain ⟨le,dom⟩ := ok i hi Y w
  rw [dom]
  apply h.receipt ok time growth (show i-s < N by omega)
  rw [Nat.add_sub_of_le le]
  exact eq

end Polylog.Fund.Lookup

namespace Polylog.Fund.Track
open Shared Work Sheet Polylog.Units Finset
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {J : Shelf V} {L : EventLog V} {x : RootPoint V}
    {a : Address V} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (h : Track G b k L x a r u) (stable : StableRoutes G b k)
    (gen : Lookup.Generated G b k (Lookup.pick G b k) J L)
include h stable gen

theorem strengthening {j : ℕ} {v : Receipt V} (get : J (u.data.route,j) = some v) :
    Net.Step G (k / den G) v.domain v.tree u.domain u.tree := by
  obtain ⟨i,hi,w,eq⟩ := gen.saved get
  change Lookup.Writes _ _ _ _ _ _ u.owner _ at w
  change L.past (i+1) = (L.past i).save u.owner v.tree at eq
  have loc := h.supported.loc
  rw [loc.latest]
  cases own : u.owner with
  | none =>
    rw [own] at w eq
    rw [loc.domain own]
    exact gen.compare Lookup.root_aligned (Nat.zero_add L.length) (fun _ _ => Subset.refl _)
      hi w eq
  | some p =>
    obtain ⟨route,j',e,q⟩ := p
    obtain ⟨c,s,v',par,routeEq,act,idx,dom⟩ := h.parent own
    subst route e
    rw [own] at w eq
    rw [dom]
    let t := v'.data.view (chooseScale G.verts.card b) s j'
    have size : t.N ≤ v'.data.tape.N := Nat.sub_le ..
    have bound := size.trans par.supported.loaded.1
    have cur := v'.ready.current j' act
    have last : t.Y t.N = s.Y := cur.last
    rw [← last]
    exact gen.compare (par.aligned stable act q) (Nat.sub_add_cancel bound)
      (fun z hz => cur.feed.grows z (z+1) (Nat.le_succ z) hz) hi w eq

theorem follows : J.Follows u := by
  intro j _ v get
  obtain ⟨i,hi,y,c,w,p,data,route⟩ := gen.previous get
  obtain ⟨rad,tape⟩ := stable L i hi.le y c v.need w p x a r u h route
  rw [data] at tape
  exact ⟨rad.symm,tape.toContinues,h.strengthening stable gen get⟩

theorem local_visit : u.Local J :=
  h.supported.local_visit (h.paths stable gen) (h.follows stable gen)

end Polylog.Fund.Track

namespace Polylog.Fund
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V]

theorem StableRoutes.complete {G : Graph V} [DecidableRel G.hard] {b k : ℕ}
    (stable : StableRoutes G b k) (sz : 0 < G.verts.card) (pos : 0 < b) :
    Lookup.Complete G b k (Lookup.pick G b k) :=
  Lookup.complete_of_local sz pos (fun _ _ gen _ _ _ _ p => p.local_visit stable gen)

/-- For the reference selection, a single consistency statement about
repeated routes suffices. No cache implementation or lookup correctness
hypothesis is supplied. This is a semantic bound, with no cost claim. -/
theorem StableRoutes.approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (G : Graph V) [DecidableRel G.hard],
      (0 < G.verts.card → ∀ k, StableRoutes G b k) → (∃ g, G.feasible g) →
      ∃ f g, Store.solve G b (fun k => Lookup.atBudget G b k (Lookup.pick G b k)) = some f ∧
        G.feasible f ∧ optimum G g ∧
        (worst G f : ℝ) ≤ 2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * (worst G g : ℝ) := by
  obtain ⟨b,pos,ratio⟩ := Lookup.approximation (V := V) ε he
  refine ⟨b,pos,?_⟩
  intro G _ stable
  exact ratio G (Lookup.pick G b) (fun sz k => (stable sz k).complete sz pos)

end Polylog.Fund
