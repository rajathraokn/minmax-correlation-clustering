import Polylog.Transfer
import Polylog.Joint

/-! A failed joint search forces the next parent solution outside
the original movement allowance. Its full original domain can be
smaller than the parent domain at the time of failure. -/
namespace Polylog.Anchor
open Finset Shared
variable {V I : Type} [DecidableEq V] {F : Scene V} {A : Table V}
    {G : Graph V} {B : ℚ} {K : System V} {d : Matrix V}

def Scene.Near (F : Scene V) (x : Matrix V) :=
  ∑ u ∈ F.Y₀, ∑ v ∈ F.Y₀, (x u v-F.d₀ u v)^2 ≤ F.b^2*F.ρ^2/10000

namespace Scene
variable (p : F.Valid G B)
include p

theorem Valid.diameter {a : V} (ha : a ∈ F.anchors) :
    mean (F.A a) (F.A a) F.d₀ ≤ 6*F.ρ := by
  obtain ⟨ax,_,_,ne⟩ := p.info ha
  rw [mean_eq]
  refine avg_le ne fun u hu => avg_le ne fun v hv => ?_
  exact (spread p.old ax hu hv).trans (by linarith)

theorem Valid.near_mean (move : F.Near d) {a k : V} (ha : a ∈ F.anchors)
    (hk : k ∈ F.anchors) :
    |mean (F.A a) (F.A k) d - mean (F.A a) (F.A k) F.d₀| ≤ F.ρ/100 := by
  obtain ⟨_,sa,ba,na⟩ := p.info ha
  obtain ⟨_,sk,bk,nk⟩ := p.info hk
  exact stable_mean na nk sa sk ba bk p.bp p.pos move

theorem Valid.margin (move : F.Near d) {a k : V} (ha : a ∈ F.anchors)
    (test : k ∈ F.tests a) {q : Query V} (qa : q.A = F.A a) (qk : q.D = F.A k) :
    128*(F.radius/4096) ≤ q.score d := by
  obtain ⟨hk,far⟩ := mem_filter.mp test
  have pos := p.pos
  have dist := (abs_le.mp (p.near_mean move ha hk)).1
  have close (x) (hx : x ∈ F.anchors) :
      mean (F.A x) (F.A x) d ≤ 6*F.ρ + F.ρ/100 := by
    linarith only [p.diameter hx,(abs_le.mp (p.near_mean move hx hx)).2]
  apply q.gap (by unfold radius; positivity)
  · rw [qa,qk]
    unfold radius at *
    linarith only [far,dist,pos]
  · rw [qa]
    unfold radius
    linarith only [close a ha,pos]
  · rw [qk]
    unfold radius
    linarith only [close k hk,pos]

/-- At fixed anchors, any successful parent observation satisfying all
the new constraints would solve the exact failed system. -/
theorem Valid.forced_restart {Z : Finset V} {R : Packet V I}
    (pkt : R.Valid G B Z)
    (actual : ∀ i, ∃ a k, (a,k) ∈ A.pairs F ∧
      (R.query i).A = F.A a ∧ (R.query i).D = F.A k)
    (failed : ¬Joint R.query R.body (Basic G B Z 1) F.Y₀ F.d₀ (F.radius/4096) F.b)
    (feasible : Basic G B Z 1 d) (kept : R.transfer K 1 d) : ¬F.Near d := by
  intro motion
  have pos : 0 < F.radius/4096 := by have := p.pos; unfold radius; positivity
  apply failed
  apply pkt.retry pos feasible _ _ kept
  · apply le_trans motion
    unfold radius
    linarith only [show 0 ≤ F.b^2*F.ρ^2 by positivity]
  · intro i
    obtain ⟨a,k,mem,l,r⟩ := actual i
    obtain ⟨both,_,test⟩ := mem_filter.mp mem
    exact p.margin motion (mem_product.mp both).1 test l r

end Scene
end Polylog.Anchor
