import Polylog.Assign

/-! No upper bound on a tested cross-mean is needed. A pivot anchor
is registered exactly when its original mean ball has size at most s. -/
namespace Polylog.Anchor.Scene
open Finset Shared
variable {V : Type} (F : Scene V)
def radius := (2:ℚ)^24 * F.ρ
def localSet (c : V) :=
  F.Y₀.filter fun u => avg (F.A c) (F.d₀ u) ≤ F.radius/2

def Motion := ∑ u ∈ F.Y₀, ∑ v ∈ F.Y₀, (F.d u v-F.d₀ u v)^2 ≤
  F.b^2*F.ρ^2/10000

variable [DecidableEq V]
def tests (c : V) := F.anchors.filter fun k => F.radius/10 ≤ mean (F.A c) (F.A k) F.d₀

variable {F} {G : Graph V} {B : ℚ} (p : F.Valid G B) {x u c : V}
    (hx : x ∈ F.Y) (hc : c ∈ F.anchors) (pivot : avg (F.A c) (F.d x) ≤ 11*F.ρ)
include p

theorem Valid.cross_motion (mo : F.Motion) {a k} (ca : a ∈ F.anchors)
    (ck : k ∈ F.anchors) :
    |mean (F.A a) (F.A k) F.d - mean (F.A a) (F.A k) F.d₀| ≤ F.ρ/100 := by
  obtain ⟨_,sa,ba,na⟩ := p.info ca
  obtain ⟨_,sk,bk,nk⟩ := p.info ck
  exact stable_mean na nk sa sk ba bk p.bp p.pos mo

include hx hc pivot

theorem Valid.close (hu : u ∈ F.Y) (reg : u ∉ F.exc) :
    avg (F.A c) (F.d₀ u) ≤ F.d x u + 12*F.ρ := by
  obtain ⟨_,sub,_,ne⟩ := p.info hc
  linarith only [pivot,p.pos,(abs_le.mp (p.stable hu reg hc)).1,
    (abs_le.mp (p.cur.mean_lip ne (sub.trans p.grows) hx hu)).1]

theorem Valid.available (hu : u ∈ F.Y) (reg : u ∉ F.exc)
    (near : F.d x u ≤ F.radius/4) : u ∈ F.localSet c := by
  refine mem_filter.mpr ⟨p.present _ hu reg,(p.close hx hc pivot hu reg).trans ?_⟩
  unfold radius at *
  linarith only [near,p.pos]

theorem Valid.sparse :
    F.localSet c ⊆ ball F.Y F.d F.radius x ∪ F.exc := by
  intro u hu
  obtain ⟨hy,low⟩ := mem_filter.mp hu
  by_cases e : u ∈ F.exc
  · exact mem_union_right _ e
  have uy := p.grows hy
  obtain ⟨_,sub,_,ne⟩ := p.info hc
  refine mem_union_left _ (mem_filter.mpr ⟨uy,?_⟩)
  have link := p.cur.via ne (sub.trans p.grows) hx uy
  have a := (abs_le.mp (p.stable uy e hc)).2
  unfold radius at *
  linarith only [pivot,p.pos,link,low,a]

theorem Valid.registered {s : ℕ} (size : F.b ≤ s)
    (cap : F.Y.card ≤ s ∨ 8*(ball F.Y F.d F.radius x).card ≤ s) :
    (F.localSet c).card ≤ s := by
  rcases cap with h|h
  · exact (card_le_card ((filter_subset _ _).trans p.grows)).trans h
  · have exc : 50*F.exc.card ≤ s := by
      have q : 50*(F.exc.card:ℚ) ≤ s := by linarith only [p.count,size]
      exact_mod_cast q
    have le := (card_le_card (p.sparse hx hc pivot)).trans (card_union_le _ _)
    omega

theorem Valid.opponent (mo : F.Motion) (hu : u ∈ F.Y) (large : F.dense u)
    (reg : u ∉ F.exc) (far : F.radius/6 ≤ F.d x u) :
    ∃ k ∈ F.tests c, avg (F.A k) (F.d₀ u) ≤ 9*F.ρ := by
  obtain ⟨k,hk,now,old⟩ := p.assign hu large
  obtain ⟨_,sa,_,na⟩ := p.info hc
  obtain ⟨_,sk,_,nk⟩ := p.info hk
  refine ⟨k,mem_filter.mpr ⟨hk,?_⟩,old reg⟩
  have link := (abs_le.mp (p.cur.bridge na nk (sa.trans p.grows) (sk.trans p.grows) hx hu)).1
  have stable := (abs_le.mp (p.cross_motion mo hc hk)).2
  unfold radius at *
  linarith only [pivot,now,link,stable,far,p.pos]

end Polylog.Anchor.Scene
