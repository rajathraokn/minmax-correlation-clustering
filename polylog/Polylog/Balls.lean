import Polylog.Pack
import Polylog.Dense
import Polylog.Distances
import Mathlib.Data.List.Pairwise

/-! Keep the entire dense ball as an anchor. Its size may vary.
This removes a selection step and uses only the supplied vertex order. -/
namespace Polylog.Anchor
open Finset Shared
variable {V : Type} [DecidableEq V] (Y : Finset V) (d : Matrix V)

def ball (r : ℚ) (u : V) := Y.filter fun v => d u v ≤ r
def eligible (r : ℚ) (a : ℕ) (u : V) := decide (a ≤ (ball Y d r u).card)
def padded (x y : V) := if x ∈ Y ∧ y ∈ Y then d x y else 0
def centers (r : ℚ) (a : ℕ) (order : List V) :=
  (greedyPack (padded Y d) (2*r) (eligible Y d r a) order).toFinset

variable {Y d} {G : Graph V} {B r : ℚ} {a : ℕ} {order : List V}

theorem centered (ord : ∀ v, v ∈ order ↔ v ∈ Y)
    {c : V} (hc : c ∈ centers Y d r a order) :
    c ∈ Y ∧ a ≤ (ball Y d r c).card := by
  obtain ⟨mem,ok⟩ := greedyPack_members (List.mem_toFinset.mp hc)
  exact ⟨(ord _).mp mem,of_decide_eq_true ok⟩

theorem padded_sym (p : Basic G B Y 1 d) (x y) : padded Y d x y = padded Y d y x := by
  by_cases hx : x ∈ Y
  · by_cases hy : y ∈ Y
    · simp [padded,hx,hy,p.sym hx hy]
    · simp [padded,hx,hy]
  · simp [padded,hx]

theorem coverage (p : Basic G B Y 1 d) (ord : ∀ v, v ∈ order ↔ v ∈ Y)
    (rr : 0 ≤ r) {u : V} (hu : u ∈ Y) (good : a ≤ (ball Y d r u).card) :
    ∃ c ∈ centers Y d r a order, d c u ≤ 2*r ∧ ∀ v ∈ ball Y d r c, d u v ≤ 3*r := by
  have diag (x) : padded Y d x x = 0 := by
    by_cases h : x ∈ Y
    · simp [padded,h,p.2.2.1 x h]
    · simp [padded,h]
  obtain ⟨c,hc,le⟩ := greedyPack_cover (elig := eligible Y d r a) diag
    (by positivity : 0 ≤ 2*r) order _ ((ord _).mpr hu) (decide_eq_true good)
  have cc : c ∈ centers Y d r a order := List.mem_toFinset.mpr hc
  have cy := (centered ord cc).1
  simp only [padded,cy,hu,and_self,ite_true] at le
  refine ⟨c,cc,le,fun v hv => ?_⟩
  obtain ⟨vy,cv⟩ := mem_filter.mp hv
  linarith only [p.tri hu cy vy,p.sym hu cy,cv,le]

theorem disjoint (p : Basic G B Y 1 d) (ord : ∀ v, v ∈ order ↔ v ∈ Y) :
    (↑(centers Y d r a order) : Set V).PairwiseDisjoint (ball Y d r) := by
  let _ : Std.Symm (fun x y => 2*r < padded Y d x y) :=
    ⟨fun x y h => by rwa [padded_sym p y x]⟩
  intro c hc k hk ne
  have cy := (centered ord hc).1
  have ky := (centered ord hk).1
  have sep := greedyPack_sep (elig := eligible Y d r a) (R := 2*r) (padded_sym p) order
  have far := sep.forall (List.mem_toFinset.mp hc) (List.mem_toFinset.mp hk) ne
  simp only [padded,cy,ky,and_self,ite_true] at far
  refine Finset.disjoint_left.mpr fun v vc vk => ?_
  obtain ⟨vy,cv⟩ := mem_filter.mp vc
  have kv := (mem_filter.mp vk).2
  linarith only [far,cv,kv,p.tri cy vy ky,p.sym vy ky]

theorem count (p : Basic G B Y 1 d) (ord : ∀ v, v ∈ order ↔ v ∈ Y)
    (r : ℚ) (ha : 0 < a) : (centers Y d r a order).card ≤ Y.card / a := by
  let S := centers Y d r a order
  rw [Nat.le_div_iff_mul_le ha]
  calc
    _ = ∑ _u ∈ S, a := by simp [S]
    _ ≤ ∑ u ∈ S, (ball Y d r u).card := sum_le_sum fun u hu => (centered ord hu).2
    _ = (S.biUnion (ball Y d r)).card := (card_biUnion (disjoint p ord)).symm
    _ ≤ Y.card := card_le_card (by
      intro v hv
      obtain ⟨_,_,h⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp h).1)

omit [DecidableEq V] in
theorem spread (p : Basic G B Y 1 d) {c : V} (hc : c ∈ Y)
    {u v} (hu : u ∈ ball Y d r c) (hv : v ∈ ball Y d r c) :
    d u v ≤ 2*r := by
  obtain ⟨uy,cu⟩ := mem_filter.mp hu
  obtain ⟨vy,cv⟩ := mem_filter.mp hv
  linarith only [cu,cv,p.tri uy hc vy,p.sym uy hc]

end Polylog.Anchor

