import Polylog.Credit

/-! The selected ranks pay for all scheduled children of this split
before any child is run. The domain S excludes vertices forced outside.
For a forced-inside vertex all ranks h are zero. -/
namespace Polylog
open Finset
variable {V I : Type} (S : Finset V) (h : I → V → ℕ) (l : List I) (e d : V → ℕ)
    (L R : ℕ)

def account (v : V) := credit R (e v) (d v)
def schedule := ranks S h l (account e d R) L R

def updated (w : List (I × ℕ)) (live : V → Bool) (v : V) :=
  credit R (e v + charge h v w (live v)) (d v + passCount h v w)

theorem no_increase {w : List (I × ℕ)} (live : V → Bool)
    (ok : ∀ v ∈ S, live v = true → ∀ a ∈ w, h a.1 v ≤ a.2+1)
    (hr : 0 < R)
    (le : actual S h w (account e d R) (fun v => (1+discount R)*account e d R v) ≤ 0) :
    ∑ v ∈ S, updated h e d R w live v ≤ ∑ v ∈ S, account e d R v := by
  rw [← sub_nonpos,← sum_sub_distrib]
  refine le_trans (sum_le_sum fun v hv => ?_) le
  have b := mul_le_mul_of_nonneg_left (multiplier h v w (live v) (ok v hv) (discount R))
    (credit_nn hr (e v) (d v))
  rw [pass_prod]
  simp only [credit,upper] at b
  simp only [updated,account,credit,pow_add]
  linarith only [b]

theorem schedule_spec {n : ℕ} (hn : 0 < n) (size : 2*n ≤ 2^L)
    (hR : 0 < R) (hr : R ≤ 4^L) (tests : l.length ≤ n^2)
    (sum : ∑ v ∈ S, account e d R v ≤ n)
    (a : V) (ha : a ∈ S) (paid : d a ≤ R * (e a+1)) (pivot : ∀ i, h i a = 0) :
    let w := schedule S h l e d L R
    w.map Prod.fst = l ∧ (∀ r ∈ w, r.2 < slots L R) ∧
    ∀ live : V → Bool, (∀ v ∈ S, live v = true → ∀ r ∈ w, h r.1 v ≤ r.2+1) →
      ∑ v ∈ S, updated h e d R w live v ≤ ∑ v ∈ S, account e d R v := by
  have floor : 1/2 ≤ account e d R a := by
    refine le_trans ?_ (credit_floor hR paid)
    have := one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n := e a)
    linarith
  obtain ⟨A,B,C⟩ := ranks_spec S h l _ hn size hR hr tests (fun v _ => credit_nn hR _ _)
    sum a ha floor pivot
  exact ⟨A,B,fun live ok => no_increase S h e d R live ok hR C⟩

end Polylog
