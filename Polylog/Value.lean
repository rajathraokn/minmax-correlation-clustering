import Polylog.Grid

/-! The LP objective itself supplies an increasing clock. New coordinates
can be ignored in the earlier sum. All comparisons use the same grid,
but neither a fixed coordinate set nor a fixed choice among optima. -/
namespace Polylog.Grid
open Finset
variable {A : Type} {S T : Finset A} {m : ℕ} {K J : Set (A → ℚ)}
    {x q y r : A → ℚ}

def value (S : Finset A) (q : A → ℚ) := 2 * ∑ a ∈ S, q a

theorem Above.nonneg (p : Above S m x q) : ∀ a ∈ S, 0 ≤ q a := by
  intro a ha
  simpa [line] using p a ha 0 (Nat.zero_le _)

theorem Opt.le_value (p : Opt S m K (fun _ => 0) x q) (uy : y ∈ K)
    (s : Above S m y r) : value S q ≤ value S r := by
  have b := p.best y uy r s
  simp only [dot,zero_mul,mul_zero,sum_const_zero,sub_zero] at b
  exact mul_le_mul_of_nonneg_left b (by norm_num : (0:ℚ) ≤ 2)

theorem Opt.range (p : Opt S m K (fun _ => 0) x q) :
    0 ≤ value S q ∧ value S q ≤ 2*S.card := by
  refine ⟨mul_nonneg (by norm_num) (sum_nonneg p.above.nonneg),?_⟩
  apply (p.le_value (r := fun _ => 1) p.mem ?_).trans
  · simp [value]
  · intro a ha i _
    apply (upper ..).trans
    obtain ⟨lo,hi⟩ := p.box _ ha
    nlinarith

theorem Opt.forward (p : Opt S m K (fun _ => 0) x q)
    (u : Opt T m J (fun _ => 0) y r) (sub : S ⊆ T) (mem : y ∈ K)
    (mid : (fun a => (x a+y a)/2) ∈ K) (hm : 0 < m) :
    value S q ≤ value T r ∧
      dist S y x ≤ value T r - value S q + 4*(T.card * mesh m) := by
  have low := p.le_value mem (r := r) (fun a ha => u.above a (sub ha))
  have mono : value S r ≤ value T r :=
    mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
      fun a ha _ => u.above.nonneg _ ha) (by norm_num : (0:ℚ) ≤ 2)
  refine ⟨low.trans mono,?_⟩
  have half : value S q ≤ 2*sq S (fun a => (x a+y a)/2) :=
    p.le_value mid (fun _ _ _ _ => upper ..)
  have size : (S.card:ℚ)*mesh m ≤ T.card*mesh m :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (sq_nonneg _)
  have inc : sq S y ≤ sq T y :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
  unfold value at half ⊢
  linarith only [half,p.close hm,u.close hm,midpoint S x y,size,inc]

end Polylog.Grid

