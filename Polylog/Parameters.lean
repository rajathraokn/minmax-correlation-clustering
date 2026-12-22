import Polylog.Sweep

/-! D = 128 L offsets and 32 R L sweep positions. The largest
available rank required is below 384 R L. -/
namespace Polylog
open Finset
def discount (R : ℕ) : ℚ := 1/(16*R)
def slots (L R : ℕ) := 8*(32*R*L)+128*L

theorem slots_le (L R : ℕ) (hR : 0 < R) : slots L R ≤ 384*R*L := by
  unfold slots
  nlinarith [Nat.mul_le_mul_right L (show 1 ≤ R from hR)]

theorem discount_spec {R : ℕ} (hR : 0 < R) :
    0 < discount R ∧ discount R ≤ 1 ∧ R*discount R = 1/16 := by
  unfold discount
  have hr : (1:ℚ) ≤ R := by exact_mod_cast hR
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  field_simp

theorem growth {R : ℕ} (hR : 0 < R) (L : ℕ) :
    (2:ℚ)^L ≤ (1+discount R/2)^(32*R*L) := by
  obtain ⟨hp,_,e⟩ := discount_spec hR
  rw [pow_mul]
  apply pow_le_pow_left₀ (by norm_num)
  refine le_trans ?_ (grow _ (show (0:ℚ) ≤ discount R/2 by positivity) (32*R))
  push_cast
  linarith

theorem reserve {L R n : ℕ} (hL : 0 < L) (hr : R ≤ 4^L) (hn : 2*n ≤ 2^L) :
    256*(R:ℚ)*n^2 ≤ total (128*L) := by
  have a : (R:ℚ) ≤ 2^(2*L) := by rw [pow_mul]; exact_mod_cast hr
  have b : (n:ℚ) ≤ 2^L := by exact_mod_cast (show n ≤ 2^L by omega)
  calc
    _ ≤ 256*(2:ℚ)^(2*L)*(2^L)^2 := by gcongr
    _ = (2:ℚ)^(8+2*L+L*2) := by rw [pow_add,pow_add,pow_mul (2:ℚ) L 2]; norm_num
    _ ≤ wt (8*(16*L-1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := total_ge (by omega)

variable {V I : Type} (S : Finset V) (h : I → V → ℕ) (l : List I) (c : V → ℚ)

def ranks (L R : ℕ) := sweep S (128*L) h l c (discount R) (32*R*L)

theorem ranks_spec {L R n : ℕ} (hn : 0 < n) (size : 2*n ≤ 2^L)
    (hR : 0 < R) (hr : R ≤ 4^L) (tests : l.length ≤ n^2)
    (nn : ∀ v ∈ S, 0 ≤ c v) (sum : ∑ v ∈ S, c v ≤ n)
    (a : V) (ha : a ∈ S) (floor : 1/2 ≤ c a) (pivot : ∀ i, h i a = 0) :
    let w := ranks S h l c L R
    w.map Prod.fst = l ∧ (∀ r ∈ w, r.2 < slots L R) ∧
      actual S h w c (fun v => (1+discount R)*c v) ≤ 0 := by
  have hL : 0 < L := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at size
    omega
  obtain ⟨hp,hp',_⟩ := discount_spec hR
  let δ : ℚ := 1/(64*R*n^2)
  have pay : 4 ≤ δ * total (128*L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (reserve hL hr size)
      (by unfold δ; positivity))
    unfold δ
    field_simp
    norm_num
  have small : l.length*δ ≤ discount R/4 := by
    have le : (l.length : ℚ) ≤ (n:ℚ)^2 := by exact_mod_cast tests
    refine (mul_le_mul_of_nonneg_right le (by unfold δ; positivity)).trans_eq ?_
    unfold δ discount
    field_simp
    ring
  refine sweep_bound S (128*L) h l c nn a ha pivot hp.le hp'
    (by unfold δ; positivity) pay small _ (by positivity) (by positivity) (sum.trans ?_)
  refine le_trans ?_ (mul_le_mul (growth hR L) floor (by norm_num) (by positivity))
  have b : 2*(n:ℚ) ≤ 2^L := by exact_mod_cast size
  linarith

end Polylog

