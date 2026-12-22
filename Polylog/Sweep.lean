import Polylog.Select

namespace Polylog
open Finset
variable {V I : Type} (S : Finset V) (D : ℕ) (h : I → V → ℕ) (l : List I) (c : V → ℚ)

def potential (t : ℕ) : ℚ := ∑ v ∈ S, c v * (l.map fun i => pre D t (h i v)).prod

theorem pot_bound (nn : ∀ v ∈ S, 0 ≤ c v) (a : V) (ha : a ∈ S)
    (pivot : ∀ i, h i a = 0) (t : ℕ) :
    c a * total D ^ l.length ≤ potential S D h l c t ∧
    potential S D h l c t ≤ (∑ v ∈ S, c v) * total D ^ l.length := by
  have constProd : (l.map fun _ => total D).prod = total D ^ l.length := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.prod_cons,List.length_cons,ih,pow_succ']
  constructor
  · have e := single_le_sum (s := S)
      (f := fun v => c v * (l.map fun i => pre D t (h i v)).prod)
      (fun v hv => mul_nonneg (nn v hv)
        (List.prod_nonneg (by simpa using fun i _ => pre_nn D t (h i v)))) ha
    simp only [pivot,pre_zero,constProd] at e
    exact e
  · rw [sum_mul]
    exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
      ((prod_bound l _ _ (fun i => pre_nn D t (h i v))
        (fun i => pre_le D t (h i v))).trans_eq constProd) (nn v hv)

theorem slow_step (F : ℕ → ℚ) (m : ℕ) (hm : 0 < m) (x : ℚ) (hx : 0 ≤ x)
    (bound : F m ≤ (1+x)^m * F 0) :
    ∃ t < m, F (t+1) ≤ (1+x)*F t := by
  by_contra! fail
  have aux (k : ℕ) (hk : k ≤ m) : (1+x)^k * F 0 ≤ F k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans
        (fail k hk).le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ',mul_assoc] at bound
  exact (fail k (by omega)).not_ge
    (bound.trans (mul_le_mul_of_nonneg_left (aux k (by omega)) (by linarith)))

theorem absorb {p δ : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 0 ≤ δ)
    (k : ℕ) (small : k*δ ≤ p/4) : (1+δ)^k*(1+p/2) ≤ 1+p := by
  have le : 1+p/2 ≤ (1-(k:ℚ)*δ)*(1+p) := by
    nlinarith [mul_le_mul_of_nonneg_right small (show 0 ≤ 1+p by linarith)]
  refine (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (1+δ)^k)).trans ?_
  rw [← mul_assoc,mul_comm _ (1-(k:ℚ)*δ)]
  exact mul_le_of_le_one_left (by linarith) (suppress _ hd _)

theorem score_bound (nn : ∀ v ∈ S, 0 ≤ c v) {p δ : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hd : 0 ≤ δ) (pay : 4 ≤ δ * total D) (small : l.length*δ ≤ p/4)
    (t : ℕ) (step : potential S D h l c (t+1) ≤ (1+p/2)*potential S D h l c t) :
    score S D t h l c (fun v => (1+p)*c v) ≤ 0 := by
  have growProd (v) : (l.map fun i => post D t (h i v)).prod ≤
      (1+δ)^l.length * (l.map fun i => pre D (t+1) (h i v)).prod := by
    refine (prod_bound l _ _ (fun i => post_nn D t (h i v))
      (fun i => step_bound D t (h i v) δ hd pay)).trans_eq ?_
    rw [List.prod_map_mul]
    simp
  have pos : 0 ≤ potential S D h l c t :=
    sum_nonneg fun v hv => mul_nonneg (nn v hv)
      (List.prod_nonneg (by simpa using fun i _ => pre_nn D t (h i v)))
  unfold score
  rw [sum_sub_distrib,sub_nonpos]
  calc
    _ ≤ (1+δ)^l.length * potential S D h l c (t+1) := by
      unfold potential
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (growProd v) (nn v hv)
    _ ≤ (1+δ)^l.length * ((1+p/2)*potential S D h l c t) :=
      mul_le_mul_of_nonneg_left step (by positivity)
    _ ≤ (1+p)*potential S D h l c t := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (absorb hp hp' hd _ small) pos
    _ = _ := by simp only [potential,mul_sum,mul_assoc]

/-- Minimize the same signed score at both stages of the algorithm. -/
def sweep (p : ℚ) (m : ℕ) :=
  let y := fun v => (1+p)*c v
  let t := best (fun t => score S D t h l c y) m
  chooseRanks S D t h l c y

theorem sweep_bound (nn : ∀ v ∈ S, 0 ≤ c v) (a : V) (ha : a ∈ S)
    (pivot : ∀ i, h i a = 0) {p δ : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 0 ≤ δ)
    (pay : 4 ≤ δ * total D) (small : l.length*δ ≤ p/4) (m : ℕ) (hm : 0 < m)
    (pos : 0 < D) (growth : ∑ v ∈ S, c v ≤ (1+p/2)^m * c a) :
    let w := sweep S D h l c p m
    w.map Prod.fst = l ∧ (∀ r ∈ w, r.2 < 8*m+D) ∧ actual S h w c (fun v => (1+p)*c v) ≤ 0 := by
  have B := pot_bound S D h l c nn a ha pivot
  have total_pos := (wt_pos 0).trans_le (total_ge pos)
  obtain ⟨t,ht,step⟩ := slow_step (potential S D h l c) m hm (p/2) (by positivity) (by
    refine (B m).2.trans ((mul_le_mul_of_nonneg_right growth (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (B 0).1 (by positivity))
  let y := fun v => (1+p)*c v
  let f := fun t => score S D t h l c y
  have e := (best_le f ht).trans (score_bound S D h l c nn hp hp' hd pay small t step)
  obtain ⟨A,B,C⟩ := select_spec S D (best f m) h pos l c y e
  exact ⟨A,fun r hr => (B r hr).trans_le (by have := best_lt f hm; omega),C⟩

end Polylog
