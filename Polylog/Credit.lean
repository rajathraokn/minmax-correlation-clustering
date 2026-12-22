import Polylog.Parameters

/-! A rank counted as a possible hit can be in a gap. The real entries
are counted only when every coordinate avoids its suffix. -/
namespace Polylog
open Finset

def credit (R e d : ℕ) : ℚ := 4^e * (1-discount R)^d

theorem credit_nn {R : ℕ} (hr : 0 < R) (e d : ℕ) : 0 ≤ credit R e d :=
  mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (discount_spec hr).2.1) _)

theorem keep_half {R : ℕ} (hr : 0 < R) : 1/2 ≤ (1-discount R)^R := by
  obtain ⟨hp,hp',e⟩ := discount_spec hr
  have aux (m : ℕ) : 1-(m:ℚ)*discount R ≤ (1-discount R)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp'))
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) m) (sq_nonneg (discount R))]
  exact le_trans (by linarith) (aux R)

theorem credit_floor {R e d : ℕ} (hr : 0 < R) (paid : d ≤ R*(e+1)) :
    2^e / 2 ≤ credit R e d := by
  obtain ⟨hp,hp',_⟩ := discount_spec hr
  have le : (1/2:ℚ)^(e+1) ≤ (1-discount R)^d := by
    refine le_trans (pow_le_pow_left₀ (by norm_num) (keep_half hr) (e+1)) ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (sub_nonneg.mpr hp') (by linarith) paid
  calc
    _ = (4:ℚ)^e * (1/2)^(e+1) := by rw [pow_succ,← mul_assoc,← mul_pow]; norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left le (by positivity)

theorem entries_le {R e d n L : ℕ} (hr : 0 < R) (paid : d ≤ R*(e+1))
    (cap : credit R e d ≤ n) (size : 2*n ≤ 2^L) : e ≤ L := by
  have h : (2:ℚ)^e ≤ 2^L := by
    have le : 2*(n:ℚ) ≤ 2^L := by exact_mod_cast size
    linarith [credit_floor hr paid]
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp h

variable {V I : Type} (h : I → V → ℕ)
def passCount (v : V) (w : List (I × ℕ)) :=
  if w.all (fun a => decide (h a.1 v ≤ a.2)) then 1 else 0

def upper (v : V) (w : List (I × ℕ)) :=
  (w.map fun a => bump (h a.1 v) a.2).prod

def charge (v : V) (w : List (I × ℕ)) (live : Bool) :=
  if live then (w.filter fun a => decide (h a.1 v > a.2)).length else 0

theorem pass_prod (v : V) (w : List (I × ℕ)) :
    (w.map fun a => below (h a.1 v) a.2).prod = (passCount h v w : ℚ) := by
  induction w with
  | nil => simp [passCount]
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    by_cases b : h a.1 v ≤ a.2 <;> simp only [below,passCount,List.all_cons,b,
      decide_true,decide_false,Bool.true_and,Bool.false_and] <;> split_ifs <;> simp_all

theorem live_prod (v : V) (w : List (I × ℕ))
    (ok : ∀ a ∈ w, h a.1 v ≤ a.2+1) :
    upper h v w = (4:ℚ)^(charge h v w true) := by
  induction w with
  | nil => simp [upper,charge]
  | cons a w ih =>
    have H := ih fun b hb => ok b (List.mem_cons_of_mem _ hb)
    change bump (h a.1 v) a.2 * upper h v w = _
    rw [H]
    have := ok a (List.mem_cons_self ..)
    by_cases b : h a.1 v ≤ a.2
    · simp [bump,below,b,show h a.1 v ≠ a.2+1 by omega,charge,not_lt.mpr b]
    · have eq : h a.1 v = a.2+1 := by omega
      simp [bump,below,eq,charge,pow_succ']

theorem multiplier (v : V) (w : List (I × ℕ)) (live : Bool)
    (ok : live = true → ∀ a ∈ w, h a.1 v ≤ a.2+1) (p : ℚ) :
    (4:ℚ)^(charge h v w live)*(1-p)^(passCount h v w) - 1 ≤
      upper h v w - (1+p)*(passCount h v w : ℚ) := by
  by_cases a : ∀ z ∈ w, h z.1 v ≤ z.2
  · have one : passCount h v w = 1 := by
      simp only [passCount,List.all_eq_true,decide_eq_true_eq]
      exact ite_eq_left a
    have none : charge h v w true = 0 := by
      simp [charge,List.filter_eq_nil_iff]
      exact fun i j hmem => a (i,j) hmem
    rw [one,live_prod h v w (fun z hz => (a z hz).trans (Nat.le_succ _)),none]
    cases live
    · simp [charge]
    · rw [none]; simp
  · have zero : passCount h v w = 0 := by
      simp only [passCount,List.all_eq_true,decide_eq_true_eq]
      exact ite_eq_right a
    rw [zero]
    cases live with
    | false =>
      have nn : 0 ≤ upper h v w :=
        List.prod_nonneg (by simpa using fun (z : I × ℕ) (_ : z ∈ w) => bump_nn (h z.1 v) z.2)
      simpa [charge] using nn
    | true => rw [live_prod h v w (ok rfl)]; simp

end Polylog


