import Polylog.Height

namespace Polylog.Units
open Finset
variable {V : Type} (G : Graph V) (k : ℕ)

def digits := G.verts.card^2*(k+k)
def endDigits := G.verts.card + (k+digits G k+1)

def InputHeight := ∀ u ∈ G.verts, ∀ v ∈ G.verts,
    Height k (G.pos u v) ∧ Height k (G.neg u v)

private theorem product_limit {I : Type} (s : Finset I) (f : I → ℕ) (b : ℕ)
    (h : ∀ i ∈ s, f i ≤ 2^b) : ∏ i ∈ s, f i ≤ 2^(s.card*b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,Nat.succ_mul,add_comm,pow_add]
    exact Nat.mul_le_mul (h _ (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

variable {G k} (h : InputHeight G k)
include h

theorem InputHeight.den_bound : den G ≤ 2^digits G k := by
  unfold den digits
  rw [pow_two,← card_product]
  apply product_limit
  rintro ⟨u,v⟩ huv
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  obtain ⟨p,q⟩ := h u hu v hv
  rw [pow_add]
  exact Nat.mul_le_mul p.1 q.1

theorem InputHeight.hi_bound : hi G ≤ 2^endDigits G k := by
  have limit (x : ℚ) (ok : Height k x) (nn : 0 ≤ x) (d : x.den ∣ den G) :
      ticks (den G) x ≤ 2^(k+digits G k) := by
    have le : (ticks (den G) x : ℚ) ≤ 2^(k+digits G k) := by
      rw [exact_ticks nn d,pow_add]
      exact mul_le_mul ((le_abs_self x).trans ok.2) (by exact_mod_cast h.den_bound)
        (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast le
  apply Finset.sup_le
  intro u hu
  calc
    _ ≤ ∑ _v ∈ G.verts, 2^(k+digits G k+1) := by
      apply sum_le_sum
      intro v hv
      have dv : (G.pos u v).den * (G.neg u v).den ∣ den G :=
        dvd_prod_of_mem (fun a : V × V => (G.pos a.1 a.2).den*(G.neg a.1 a.2).den)
          (mem_product.mpr ⟨hu,hv⟩ : (u,v) ∈ G.verts ×ˢ G.verts)
      rw [pow_succ,mul_two]
      exact Nat.add_le_add (limit _ (h u hu v hv).1 (G.pos_nn _ _)
        (dvd_trans (dvd_mul_right _ _) dv))
        (limit _ (h u hu v hv).2 (G.neg_nn _ _) (dvd_trans (dvd_mul_left _ _) dv))
    _ = G.verts.card * 2^(k+digits G k+1) := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ 2^endDigits G k := by
      rw [endDigits,pow_add _ G.verts.card]
      exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)

theorem InputHeight.budget {j : ℕ} (hj : j ≤ hi G) : Height (endDigits G k) (j/den G) := by
  have dp : 0 < den G := by exact_mod_cast pos G
  have b := h.den_bound
  have le : digits G k ≤ endDigits G k := by unfold endDigits; omega
  constructor
  · rw [div_eq_mul_inv]
    have dvd := Rat.mul_den_dvd (j : ℚ) (den G : ℚ)⁻¹
    have eq : (j:ℚ).den = 1 := by simp
    rw [eq,one_mul,Rat.inv_natCast_den_of_pos dp] at dvd
    exact (Nat.le_of_dvd dp dvd).trans
      (b.trans (Nat.pow_le_pow_right (by decide) le))
  · rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pos G).le)]
    have one : (1:ℚ) ≤ den G := by exact_mod_cast dp
    exact (div_le_self (Nat.cast_nonneg j) one).trans (by exact_mod_cast hj.trans h.hi_bound)

end Polylog.Units
