import Polylog.Base

/-! Half-open windows, indexed from zero. The only data needed by the
selector is the number h of available left endpoints ≤ the coordinate.
When h = j+1 the coordinate could already be past window j. Counting
it as a hit is a safe upper bound even when the windows have gaps. -/
namespace Polylog
open Finset

def below (h j : ℕ) : ℚ := if h ≤ j then 1 else 0
def bump (h j : ℕ) : ℚ := below h j + if h = j+1 then 4 else 0
def wt (z : ℕ) := (2 : ℚ) ^ (z/8)
def mass (D : ℕ) (f : ℕ → ℚ) := ∑ z ∈ range D, wt z * f z
def total (D : ℕ) := mass D (fun _ => 1)
def pre (D t h : ℕ) := mass D (fun z => below h (8*t+z))
def post (D t h : ℕ) := mass D (fun z => bump h (8*t+z))

theorem wt_pos (z : ℕ) : 0 < wt z := by unfold wt; positivity
theorem below_nn (h j : ℕ) : 0 ≤ below h j := by unfold below; split <;> norm_num
theorem bump_nn (h j : ℕ) : 0 ≤ bump h j := by
  unfold bump
  exact add_nonneg (below_nn _ _) (by split <;> norm_num)

theorem mass_mono {D : ℕ} {f g : ℕ → ℚ} (h : ∀ i < D, f i ≤ g i) :
    mass D f ≤ mass D g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (wt_pos i).le

theorem mass_nn (D : ℕ) {f : ℕ → ℚ} (h : ∀ i, 0 ≤ f i) : 0 ≤ mass D f :=
  sum_nonneg fun i _ => mul_nonneg (wt_pos i).le (h i)

theorem total_ge {z D : ℕ} (h : z < D) : wt z ≤ total D := by
  simp only [total,mass,mul_one]
  exact single_le_sum (f := wt) (fun i _ => (wt_pos i).le) (mem_range.mpr h)

theorem pre_nn (D t h : ℕ) : 0 ≤ pre D t h := mass_nn _ fun _ => below_nn _ _
theorem post_nn (D t h : ℕ) : 0 ≤ post D t h := mass_nn _ fun _ => bump_nn _ _
theorem pre_zero (D t : ℕ) : pre D t 0 = total D := by simp [pre,below,total]
theorem pre_le (D t h : ℕ) : pre D t h ≤ total D := by
  apply mass_mono
  intro i _
  unfold below
  split <;> norm_num

theorem pre_step (D t h : ℕ) : pre D t h ≤ pre D (t+1) h := by
  apply mass_mono
  intro i _
  unfold below
  split_ifs <;> first | norm_num; done | omega

private theorem hit_le {D t h z : ℕ} (hz : z < D) (hit : h = 8*t+z+1) (big : 7 ≤ z) :
    pre D t h + 4*wt z ≤ pre D (t+1) h := by
  let f := fun j => wt j * below h (8*(t+1)+j) - wt j * below h (8*t+j)
  have nn (j) : 0 ≤ f j := by
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ (wt_pos j).le
    unfold below
    split_ifs <;> first | norm_num; done | omega
  have inside (i : ℕ) (hi : i ∈ range 8) : wt z / 2 ≤ f (z-7+i) := by
    have := mem_range.mp hi
    have e : h ≤ 8*(t+1)+(z-7+i) := by omega
    have b : ¬ h ≤ 8*t+(z-7+i) := by omega
    simp only [f,below,e,b,ite_false,ite_true,mul_one,mul_zero,sub_zero]
    rw [div_le_iff₀ (by norm_num : (0:ℚ)<2)]
    unfold wt
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have block := sum_le_sum inside
  rw [sum_const,card_range,nsmul_eq_mul] at block
  have le : ∑ i ∈ range (z+1), f i ≤ ∑ i ∈ range D, f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hz) fun j _ _ => nn j
  rw [show z+1 = z-7+8 by omega,sum_range_add] at le
  have prefix_nn : 0 ≤ ∑ i ∈ range (z-7), f i := sum_nonneg fun i _ => nn i
  have diff : ∑ i ∈ range D, f i = pre D (t+1) h - pre D t h := by
    simp only [f,sum_sub_distrib,pre,mass]
  rw [diff] at le
  norm_num at block
  linarith

/-- A multiplicative boundary correction. Only hits among the first
seven offsets need slack, and the next prefix then has full mass. -/
theorem step_bound (D t h : ℕ) (δ : ℚ) (pos : 0 ≤ δ) (pay : 4 ≤ δ * total D) :
    post D t h ≤ (1+δ)*pre D (t+1) h := by
  have slack : pre D (t+1) h ≤ (1+δ)*pre D (t+1) h := by
    nlinarith [mul_nonneg pos (pre_nn D (t+1) h)]
  by_cases hit : ∃ z < D, h = 8*t+z+1
  · obtain ⟨z,hz,e⟩ := hit
    have change : post D t h = pre D t h + 4*wt z := by
      simp only [post,pre,mass,bump,mul_add,sum_add_distrib]
      have key (i : ℕ) : h = 8*t+i+1 ↔ i = z := by omega
      simp only [key,mul_ite,mul_zero,sum_ite_eq',mem_range,hz,ite_true]
      ring
    rw [change]
    by_cases large : 7 ≤ z
    · exact (hit_le hz e large).trans slack
    · have full : pre D (t+1) h = total D := by
        unfold pre total
        congr 1
        funext i
        exact ite_eq_left (by omega)
      have small : wt z = 1 := by rw [wt,show z/8 = 0 by omega,pow_zero]
      rw [small,full]
      linarith [pre_le D t h]
  · refine le_trans ?_ ((pre_step D t h).trans slack)
    apply mass_mono
    intro i hi
    have ne : h ≠ 8*t+i+1 := fun e => hit ⟨i,hi,e⟩
    simp [bump,ne]

end Polylog
