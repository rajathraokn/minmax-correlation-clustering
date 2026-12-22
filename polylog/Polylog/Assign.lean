import Polylog.Balls

/-! Full-ball anchors keep their original indices throughout an epoch.
Only the pivot may need to borrow a stable neighbor's assignment. -/
namespace Polylog.Anchor
open Finset Shared
variable {V : Type}

structure Scene (V : Type) where
  Y₀ : Finset V
  Y : Finset V
  order : List V
  exc : Finset V
  d₀ : Matrix V
  d : Matrix V
  h : ℕ
  b : ℚ
  ρ : ℚ

namespace Scene
variable (F : Scene V)
def A (c : V) := ball F.Y₀ F.d₀ (3*F.ρ) c
def anchors [DecidableEq V] := centers F.Y₀ F.d₀ (3*F.ρ) ((F.h+1)/2) F.order
def dense (u : V) := F.h ≤ (ball F.Y F.d F.ρ u).card

structure Valid [DecidableEq V] (G : Graph V) (B : ℚ) : Prop where
  old : Basic G B F.Y₀ 1 F.d₀
  cur : Basic G B F.Y 1 F.d
  ord : ∀ u, u ∈ F.order ↔ u ∈ F.Y₀
  grows : F.Y₀ ⊆ F.Y
  fresh : (↑(F.Y \ F.Y₀).card : ℚ) ≤ F.b/100
  present : ∀ u ∈ F.Y, u ∉ F.exc → u ∈ F.Y₀
  count : (F.exc.card:ℚ) ≤ 2*F.b/100
  pos : 0 < F.ρ
  bp : 0 < F.b
  low : F.b ≤ ((F.h+1)/2 : ℕ)
  move : ∀ u ∈ F.Y, u ∉ F.exc →
    ∑ v ∈ F.Y₀, (F.d u v-F.d₀ u v)^2 ≤ F.b*F.ρ^2/10000

variable [DecidableEq V] {F} {G : Graph V} {B : ℚ} (p : F.Valid G B)
include p

theorem Valid.bh : F.b ≤ F.h := by
  exact p.low.trans (by exact_mod_cast (show (F.h+1)/2 ≤ F.h by omega))

theorem Valid.info {c} (hc : c ∈ F.anchors) :
    c ∈ F.Y₀ ∧ F.A c ⊆ F.Y₀ ∧ F.b ≤ (F.A c).card ∧ (F.A c).Nonempty := by
  obtain ⟨cy,big⟩ := centered p.ord hc
  have b : F.b ≤ (F.A c).card := p.low.trans (by exact_mod_cast big)
  exact ⟨cy,filter_subset ..,b,card_pos.mp (by exact_mod_cast p.bp.trans_le b)⟩

theorem Valid.stable {v c} (hv : v ∈ F.Y) (reg : v ∉ F.exc) (hc : c ∈ F.anchors) :
    |avg (F.A c) (F.d v) - avg (F.A c) (F.d₀ v)| ≤ F.ρ/100 := by
  obtain ⟨_,sub,big,ne⟩ := p.info hc
  exact stable_row v ne big p.bp p.pos ((sum_le_sum_of_subset_of_nonneg sub
    fun _ _ _ => sq_nonneg _).trans (p.move _ hv reg))

theorem Valid.neighbor {u} (hu : u ∈ F.Y) (large : F.dense u) :
    ∃ v ∈ F.Y, v ∉ F.exc ∧ F.d u v ≤ F.ρ ∧ (u ∉ F.exc → v = u) := by
  by_cases e : u ∈ F.exc
  · have n : ¬ball F.Y F.d F.ρ u ⊆ F.exc := by
      intro sub
      have b : F.b ≤ F.exc.card :=
        p.bh.trans (by exact_mod_cast (Nat.le_trans large (card_le_card sub)))
      linarith [p.count,p.bp]
    obtain ⟨v,hv,reg⟩ := not_subset.mp n
    exact ⟨v,(mem_filter.mp hv).1,reg,(mem_filter.mp hv).2,fun ne => (ne e).elim⟩
  · exact ⟨u,hu,e,(p.cur.2.2.1 u hu).trans_le p.pos.le,fun _ => rfl⟩

theorem Valid.assign {u} (hu : u ∈ F.Y) (large : F.dense u) :
    ∃ c ∈ F.anchors, avg (F.A c) (F.d u) ≤ 11*F.ρ ∧
      (u ∉ F.exc → avg (F.A c) (F.d₀ u) ≤ 9*F.ρ) := by
  obtain ⟨v,hv,reg,near,fixed⟩ := p.neighbor hu large
  have big : F.h ≤ (ball F.Y F.d (2*F.ρ) v).card := by
    refine le_trans large (card_le_card fun z hz => ?_)
    obtain ⟨zy,uz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨zy,by linarith only [near,uz,p.cur.sym hv hu,p.cur.tri hv hu zy]⟩
  have ok := ball_stable F.d F.d₀ F.Y₀ F.Y v F.h F.ρ p.pos big
    (by linarith [p.fresh,p.bh]) ((p.move v hv reg).trans (by
      linarith only [mul_le_mul_of_nonneg_right p.bh (sq_nonneg F.ρ)]))
  obtain ⟨c,hc,_,close⟩ := coverage p.old p.ord (by linarith [p.pos] : 0 ≤ 3*F.ρ)
    (p.present v hv reg) ok
  obtain ⟨_,sub,_,ne⟩ := p.info hc
  have bound : avg (F.A c) (F.d₀ v) ≤ 9*F.ρ :=
    avg_le ne fun z hz => by linarith [close z hz]
  refine ⟨c,hc,?_,fun h => by rw [← fixed h]; exact bound⟩
  linarith only [bound,p.pos,near,(abs_le.mp (p.stable hv reg hc)).2,
    (abs_le.mp (p.cur.mean_lip ne (sub.trans p.grows) hu hv)).2]

end Scene
end Polylog.Anchor
