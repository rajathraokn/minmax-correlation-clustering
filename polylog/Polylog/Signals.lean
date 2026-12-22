import Polylog.Register
import Polylog.Local

/-! Derive the near, far and shared-row bounds needed for a split from
the anchor construction and two observations of the joint LP. -/
namespace Polylog.Anchor.Scene
open Finset Shared
variable {V I : Type} [DecidableEq V]
variable (F : Scene V)

/-- The pivot gets its own test family. Matrix t is shared with the
families of all other registered pivots of this parameter pair. -/
structure Family (I : Type) where
  center : V
  c : V
  opponent : I → V
  e₀ : I → Matrix V
  e : I → Matrix V
  t₀ : Matrix V
  t : Matrix V
  exc : V → Bool
  old : V → V

namespace Family
variable (J : Family (V := V) I)

def pivot : Windows.Pivot V :=
  ⟨J.center,F.radius,F.d,J.t,J.old,J.exc⟩

structure Prepared (Z : Finset V) (W : Windows V I) (G : Graph V) (B : ℚ) : Prop where
  valid : F.Valid G B
  motion : F.Motion
  sub : Z ⊆ F.Y
  dense : ∀ u ∈ Z, F.dense u
  center : J.center ∈ Z
  anchor : J.c ∈ F.anchors
  near : avg (F.A J.c) (F.d J.center) ≤ 11*F.ρ
  queries : ∀ i, J.opponent i ∈ F.tests J.c
  complete : ∀ k ∈ F.tests J.c, ∃ i, J.opponent i = k
  test : ∀ i, Basic G B F.Y 1 (J.e i)
  sep : ∀ i, 9/10 ≤ mean (F.A J.c) (F.A (J.opponent i)) (J.e i)
  base : ∀ i u v, 128*(F.radius/4096)*J.e₀ i u v ≤ J.t₀ u v
  link : ∀ i u v, 128*(F.radius/4096)*J.e i u v ≤ J.t u v
  oldReg : ∀ u ∈ Z, J.exc u = false → u ∉ F.exc
  shared : ∀ u ∈ Z, J.exc u = false →
    u ∉ marks F.Y₀ (F.radius/4096) F.b F.d₀ J.t₀
  stable : ∀ u ∈ Z, J.exc u = false → ∀ i,
    ∑ v ∈ F.Y₀, (J.e i u v-J.e₀ i u v)^2 ≤ F.b*W.width^2/10000
  oldRep : ∀ u ∈ Z, J.exc u = true →
    J.old u ∈ F.Y ∧ F.d u (J.old u) ≤ F.radius/65536
  values : ∀ i v, W.y i v = avg (F.A J.c) (J.e i v)
  layout : ∀ i j, j < W.count →
    1/8 ≤ W.start i j ∧ W.start i j + 3*W.width ≤ 3/8
  width : W.width ≤ 1

variable {F J} {Z : Finset V} {W : Windows V I} {G : Graph V} {B : ℚ}
    (p : J.Prepared F Z W G B)
include p

theorem Prepared.geometry : (J.pivot F).Geometry Z := by
  have x := p.sub p.center
  have d := p.valid.cur
  refine ⟨p.center,?_,d.2.2.1 _ x,fun _ hu _ hv => d.radial x (p.sub hu) (p.sub hv),
    ?_,?_⟩
  · change 0 < F.radius
    unfold radius
    exact mul_pos (by norm_num) p.valid.pos
  · intro u hu v hv
    change F.d u v ≤ F.d J.center u + F.d J.center v
    linarith only [d.tri (p.sub hu) x (p.sub hv),d.sym (p.sub hu) x]
  · intro u hu ex
    obtain ⟨hy,le⟩ := p.oldRep u hu ex
    exact (d.radial x (p.sub hu) hy).trans le

theorem Prepared.small {u k : V} (hu : u ∈ Z) (reg : J.exc u = false)
    (ck : k ∈ F.anchors) (near : avg (F.A k) (F.d₀ u) ≤ F.radius/4096) (i : I) :
    avg (F.A k) (J.e i u) ≤ 1/16 := by
  have v := p.valid
  obtain ⟨ky,sub,big,ne⟩ := v.info ck
  have pos : 0 < F.radius/4096 := by unfold radius; have := v.pos; positivity
  have base : avg (F.A k) (J.e₀ i u) ≤ 1/32 :=
    unmarked v.old (v.present _ (p.sub hu) (p.oldReg _ hu reg))
      (p.shared _ hu reg) sub big v.bp pos
      (fun a ha b hb => (spread v.old ky ha hb).trans (by unfold radius; linarith [v.pos]))
      near (fun a _ => p.base i u a)
  have diff := stable_row (d := J.e i) (d₀ := J.e₀ i) u ne big v.bp W.pos
    ((sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans (p.stable u hu reg i))
  change |avg (F.A k) (J.e i u) - avg (F.A k) (J.e₀ i u)| ≤ W.width/100 at diff
  linarith only [base,(abs_le.mp diff).2,p.width]

theorem Prepared.signals : (J.pivot F).Signals Z W := by
  have v := p.valid
  have center := p.sub p.center
  obtain ⟨_,sa,_,na⟩ := v.info p.anchor
  have le := sa.trans v.grows
  refine ⟨p.layout,?_,?_,?_⟩
  · intro u hu reg low i
    rw [p.values]
    apply p.small hu reg p.anchor _ i
    have old := v.close center p.anchor p.near (p.sub hu) (p.oldReg u hu reg)
    change F.d J.center u ≤ F.radius/8192 at low
    unfold radius at *
    linarith only [low,old,v.pos]
  · intro u hu reg far _
    obtain ⟨k,hk,low⟩ := v.opponent center p.anchor p.near p.motion
      (p.sub hu) (p.dense u hu) (p.oldReg u hu reg) far
    obtain ⟨i,rfl⟩ := p.complete k hk
    have ck := (mem_filter.mp hk).1
    have sm := p.small hu reg ck (by unfold radius; linarith only [low,v.pos]) i
    obtain ⟨_,sk,_,nk⟩ := v.info ck
    have e := p.test i
    have link := (abs_le.mp (e.bridge na nk le (sk.trans v.grows) (p.sub hu) (p.sub hu))).2
    refine ⟨i,?_⟩
    rw [p.values]
    linarith only [p.sep i,link,e.2.2.1 u (p.sub hu),sm]
  · intro u hu z hz i
    change F.radius/32*(W.y i z-W.y i u) ≤ J.t u z
    rw [p.values,p.values]
    have diff := (abs_le.mp ((p.test i).mean_lip na le (p.sub hu) (p.sub hz))).1
    have nn : 0 ≤ F.radius := by unfold radius; have := v.pos; positivity
    linarith only [p.link i u z,mul_le_mul_of_nonneg_left diff nn]

end Family
end Polylog.Anchor.Scene
