import Polylog.Convex
import Polylog.Transfer

/-! Midpoint closure for the shared search with any fixed mask. -/
namespace Polylog.Shared
open Finset
variable {V : Type} {Y T : Finset V} {G : Graph V} {B E b : ℚ}
    {d x y : Matrix V}

def mix (x y : Matrix V) : Matrix V := fun u v => (x u v+y u v)/2

theorem Basic.mix_mem (p : Basic G B Y 1 x) (q : Basic G B Y 1 y) :
    Basic G B Y 1 (mix x y) :=
  (Built.start (G := G) (B := B) Y).midpoint p q

theorem mean_mix (A D : Finset V) (x y : Matrix V) :
    mean A D (mix x y) = (mean A D x+mean A D y)/2 := by
  have eq : mix x y = scale (1/2) (plus x y) := by
    funext a b
    unfold mix scale plus
    ring
  rw [eq,mean_scale,mean_add]
  ring

theorem Query.mix_mem {i : Query V} (p : i.distinguished 1 x)
    (q : i.distinguished 1 y) : i.distinguished 1 (mix x y) := by
  unfold distinguished
  rw [mean_mix,mean_mix,mean_mix]
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

theorem fee_mix (E a s t : ℚ) :
    2*fee E a ((s+t)/2) ≤ fee E a s+fee E a t := by
  unfold fee
  split
  · have l := le_max_left (s-3*E) (0:ℚ)
    have r := le_max_left (t-3*E) (0:ℚ)
    have a := le_max_right (s-3*E) (0:ℚ)
    have b := le_max_right (t-3*E) (0:ℚ)
    rcases le_total ((s+t)/2-3*E) 0 with h|h
    · rw [max_eq_right h]
      linarith only [a,b]
    · rw [max_eq_left h]
      linarith only [l,r]
  · norm_num

theorem Trial.mix_mem (p : Trial T E b d x) (q : Trial T E b d y) :
    Trial T E b d (mix x y) := by
  have a : 2*(∑ u ∈ T, row T E d (mix x y) u) ≤
      (∑ u ∈ T, row T E d x u)+(∑ u ∈ T, row T E d y u) := by
    simp only [row,mix,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => fee_mix ..
  unfold Trial at *
  linarith only [a,p,q]

theorem Trial.smaller (p : Trial T E b d x) (h : ∀ u v, y u v ≤ x u v) :
    Trial T E b d y := by
  refine le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) p
  unfold fee
  split
  · exact max_le_max (sub_le_sub (h u v) le_rfl) le_rfl
  · exact le_rfl

end Polylog.Shared

