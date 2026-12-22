import Polylog.Credit
import Polylog.Labels
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Accounting for a frozen extraction. A positive incidence may be
separated by many calls or windows. Following one decreasing chain
suffices, so no uniqueness assumption on a charge is needed. -/
namespace Polylog
open Finset
variable {V C : Type}

structure Graph (V : Type) where
  verts : Finset V
  pos : V → V → ℚ
  neg : V → V → ℚ
  hard : V → V → Prop
  pos_nn : ∀ u v, 0 ≤ pos u v
  neg_nn : ∀ u v, 0 ≤ neg u v

namespace Graph
variable (G : Graph V)

def load (f : V → ℕ) (u : V) :=
  ∑ v ∈ G.verts, if f u = f v then G.neg u v else G.pos u v

def feasible (f : V → ℕ) := ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.hard u v → f u ≠ f v

def cost (d : V → V → ℚ) (u : V) :=
  ∑ v ∈ G.verts, (G.pos u v*d u v + G.neg u v*(1-d u v))

def PositiveRow (u : V) (x : V → ℚ) (B : ℚ) :=
  (∀ v ∈ G.verts, 0 ≤ x v) ∧ (∑ v ∈ G.verts, G.pos u v*x v) ≤ B

/-- Each row may be zero-padded off its local domain. -/
structure Trace (C : Type) (u : V) (f : V → ℕ) (B : ℚ) (price : ℕ)
    (R L J : ℕ) where
  calls : Finset C
  rank : C → ℕ
  cut : C → V → Prop
  row : C → ℕ → V → ℚ
  entries : ℕ
  payments : ℕ
  paid : payments ≤ R*(entries+1)
  cap : credit R entries payments ≤ G.verts.card
  count : calls.card ≤ R*(entries+1)
  start : ∀ v ∈ G.verts, f u ≠ f v → 0 < G.pos u v → ∃ c ∈ calls, cut c v
  step : ∀ v ∈ G.verts, ∀ c ∈ calls, cut c v →
    (∃ i < 1+(J+1)^2, 1 ≤ price * row c i v) ∨
    (∃ c' ∈ calls, rank c' < rank c ∧ cut c' v)
  budget : ∀ c ∈ calls, ∀ i < 1+(J+1)^2, G.PositiveRow u (row c i) B

variable {G} {u : V} {f : V → ℕ} {B : ℚ} {price R L J : ℕ}
variable (T : G.Trace C u f B price R L J)

def Trace.rows (T : G.Trace C u f B price R L J) :=
  T.calls ×ˢ range (1+(J+1)^2)

include T in
theorem Trace.direct {v} (hv : v ∈ G.verts) (ne : f u ≠ f v) (p : 0 < G.pos u v) :
    ∃ a ∈ T.rows, 1 ≤ price * T.row a.1 a.2 v := by
  classical
  obtain ⟨c,hc,e⟩ := T.start v hv ne p
  let D := T.calls.filter fun c => T.cut c v
  obtain ⟨a,ha,least⟩ := exists_min_image D T.rank ⟨c,mem_filter.mpr ⟨hc,e⟩⟩
  obtain ⟨ac,h⟩ := mem_filter.mp ha
  rcases T.step v hv a ac h with ⟨i,hi,hit⟩|⟨b,hb,lt,cut⟩
  · exact ⟨(a,i),mem_product.mpr ⟨ac,mem_range.mpr hi⟩,hit⟩
  · exact (lt.not_ge (least b (mem_filter.mpr ⟨hb,cut⟩))).elim

def factor (price R L J : ℕ) := 2+price*(R*(L+1)*(1+(J+1)^2))

include T in
theorem Trace.bound (hp : 0 < R) (size : 2*G.verts.card ≤ 2^L)
    (bn : 0 ≤ B) (d : V → V → ℚ) (box : ∀ v ∈ G.verts, 0 ≤ d u v ∧ d u v ≤ 1)
    (small : ∀ v ∈ G.verts, f u = f v → d u v < 1/2)
    (root : G.cost d u ≤ B) :
    G.load f u ≤ factor price R L J * B := by
  have billing (a) (ha : a ∈ T.rows) : G.PositiveRow u (T.row a.1 a.2) B := by
    obtain ⟨ac,h⟩ := mem_product.mp ha
    exact T.budget _ ac _ (mem_range.mp h)
  let costRow := fun (a : C × ℕ) v => G.pos u v * T.row a.1 a.2 v
  have localLe (v) (hv : v ∈ G.verts) :
      (if f u = f v then G.neg u v else G.pos u v) ≤
      2*(G.pos u v*d u v + G.neg u v*(1-d u v)) +
       price * ∑ a ∈ T.rows, costRow a v := by
    have nn (a) (ha : a ∈ T.rows) : 0 ≤ costRow a v :=
      mul_nonneg (G.pos_nn _ _) ((billing _ ha).1 _ hv)
    have term := mul_nonneg (G.pos_nn u v) (box v hv).1
    have other := mul_nonneg (G.neg_nn u v) (sub_nonneg.mpr (box v hv).2)
    have nonneg := mul_nonneg (Nat.cast_nonneg (α := ℚ) price) (sum_nonneg nn)
    split
    next eq =>
      linarith only [term,nonneg,mul_le_mul_of_nonneg_left (small v hv eq).le (G.neg_nn u v)]
    next ne =>
      rcases (G.pos_nn u v).eq_or_lt with zero|lt
      · linarith only [zero,nonneg,term,other]
      obtain ⟨a,ha,hit⟩ := T.direct hv ne lt
      have pay : G.pos u v ≤ price*∑ b ∈ T.rows, costRow b v := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum nn ha)
          (Nat.cast_nonneg _))
        unfold costRow
        linarith only [mul_le_mul_of_nonneg_left hit lt.le]
      linarith only [pay,term,other]
  have count : T.rows.card ≤ R*(L+1)*(1+(J+1)^2) := by
    rw [rows,card_product,card_range]
    have n := entries_le hp T.paid T.cap size
    exact Nat.mul_le_mul_right _ (T.count.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ n)))
  refine (sum_le_sum localLe).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (s := G.verts) (t := T.rows)]
  have rowsum : (∑ a ∈ T.rows, ∑ v ∈ G.verts, costRow a v) ≤ (T.rows.card:ℚ)*B := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun a ha => (billing _ ha).2
  have c := mul_le_mul_of_nonneg_left (rowsum.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) bn)) (Nat.cast_nonneg (α := ℚ) price)
  unfold factor
  push_cast at c ⊢
  unfold cost at root
  linarith only [root,c]

end Graph
end Polylog
