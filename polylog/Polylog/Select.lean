import Polylog.Offset

/-! No product distribution is enumerated. The two coefficients at each
vertex record the two products already fixed. All masses are unnormalized. -/
namespace Polylog
open Finset
variable {V I : Type} (S : Finset V) (D t : ℕ) (h : I → V → ℕ)

def score (l : List I) (x y : V → ℚ) : ℚ :=
  ∑ v ∈ S, (x v * (l.map fun i => post D t (h i v)).prod -
           y v * (l.map fun i => pre D t (h i v)).prod)

def fixOne (l : List I) (x y : V → ℚ) (i : I) (z : ℕ) :=
  score S D t h l (fun v => x v * bump (h i v) (8*t+z))
    (fun v => y v * below (h i v) (8*t+z))

def chooseRanks : List I → (V → ℚ) → (V → ℚ) → List (I × ℕ)
  | [], _, _ => []
  | i::l, x, y =>
    let j := 8*t + best (fixOne S D t h l x y i) D
    (i,j) :: chooseRanks l (fun v => x v * bump (h i v) j) (fun v => y v * below (h i v) j)

def actual (w : List (I × ℕ)) (x y : V → ℚ) :=
  ∑ v ∈ S, (x v * (w.map fun a => bump (h a.1 v) a.2).prod -
           y v * (w.map fun a => below (h a.1 v) a.2).prod)

theorem weighted_fix (l : List I) (x y : V → ℚ) (i : I) :
    mass D (fixOne S D t h l x y i) = score S D t h (i::l) x y := by
  simp only [mass,fixOne,score,List.map_cons,List.prod_cons,post,pre]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp only [sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  ring

theorem best_nonpos (pos : 0 < D) (f : ℕ → ℚ) (bound : mass D f ≤ 0) :
    f (best f D) ≤ 0 := by
  by_contra! bad
  have ht := (wt_pos 0).trans_le (total_ge pos)
  have aux : total D * f (best f D) ≤ mass D f := by
    rw [total,mass,sum_mul]
    exact sum_le_sum fun z hz => by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (best_le _ (mem_range.mp hz)) (wt_pos z).le
  exact (mul_pos ht bad).not_ge (aux.trans bound)

theorem select_spec (pos : 0 < D) (l : List I) (x y : V → ℚ)
    (bound : score S D t h l x y ≤ 0) :
    let w := chooseRanks S D t h l x y
    w.map Prod.fst = l ∧ (∀ a ∈ w, a.2 < 8*t + D) ∧ actual S h w x y ≤ 0 := by
  induction l generalizing x y with
  | nil => exact ⟨rfl,by simp [chooseRanks],bound⟩
  | cons i l ih =>
    let f := fixOne S D t h l x y i
    let j := 8*t + best f D
    have le : f (best f D) ≤ 0 :=
      best_nonpos D pos f ((weighted_fix S D t h l x y i).trans_le bound)
    obtain ⟨a,b,c⟩ := ih (fun v => x v * bump (h i v) j) (fun v => y v * below (h i v) j) le
    simp only [chooseRanks]
    refine ⟨congrArg (List.cons i) a,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact Nat.add_lt_add_left (best_lt f pos) _
      · exact b _ hu
    · simpa only [actual,List.map_cons,List.prod_cons,mul_assoc] using c

end Polylog
