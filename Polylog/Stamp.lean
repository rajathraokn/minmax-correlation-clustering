import Polylog.Value
import Mathlib.Order.Interval.Finset.Nat

/-! One integer per observation and level determines the epoch.
Equal stamps directly bound both clock change and vertex arrivals.
Only a difference of stamps matters for a record created late. -/
namespace Polylog.Motion
open Finset

def gauge (Δ b c : ℚ) (k : ℕ) := c/Δ + 100*k/b
def stamp (Δ b c : ℚ) (k : ℕ) := ⌊gauge Δ b c k⌋₊

variable {Δ b x y : ℚ} {m n : ℕ}

theorem stamp_mono (pd : 0 < Δ) (pb : 0 < b) (xy : x ≤ y) (mn : m ≤ n) :
    stamp Δ b x m ≤ stamp Δ b y n := by
  apply Nat.floor_mono
  unfold gauge
  gcongr

theorem same_stamp (pd : 0 < Δ) (pb : 0 < b) (nx : 0 ≤ x)
    (xy : x ≤ y) (mn : m ≤ n) (eq : stamp Δ b x m = stamp Δ b y n) :
    y-x < Δ ∧ 100*((n:ℚ)-m) < b := by
  have v := Nat.lt_floor_add_one (gauge Δ b y n)
  have w : (stamp Δ b x m:ℚ) ≤ gauge Δ b x m := Nat.floor_le (by unfold gauge; positivity)
  rw [eq] at w
  unfold stamp at w
  have j := v.trans_le (add_le_add_left w 1)
  unfold gauge at j
  have a : x/Δ ≤ y/Δ := by gcongr
  have d : 100*(m:ℚ)/b ≤ 100*(n:ℚ)/b := by gcongr
  constructor
  · rw [← div_lt_one pd,sub_div]
    linarith
  · rw [← div_lt_one pb,mul_sub,sub_div]
    linarith

theorem stamp_span (pd : 0 < Δ) (pb : 0 < b) (ny : 0 ≤ y) :
    (stamp Δ b y n:ℚ) - stamp Δ b x m < 1+(y-x)/Δ + 100*((n:ℚ)-m)/b := by
  have lo := Nat.lt_floor_add_one (gauge Δ b x m)
  have hi : (stamp Δ b y n:ℚ) ≤ gauge Δ b y n := Nat.floor_le (by unfold gauge; positivity)
  unfold stamp at hi ⊢
  unfold gauge at hi lo ⊢
  rw [sub_div,mul_sub,sub_div]
  linarith

/-- Count occupied epochs even if stamps skip values, or a record
makes no observations. -/
theorem stamp_count (pd : 0 < Δ) (pb : 0 < b) (ny : 0 ≤ y)
    (xy : x ≤ y) (mn : m ≤ n) (T : Finset ℕ) (u : ℕ → ℚ) (v : ℕ → ℕ)
    (bounds : ∀ i ∈ T, x ≤ u i ∧ u i ≤ y ∧ m ≤ v i ∧ v i ≤ n) :
    ((T.image fun i => stamp Δ b (u i) (v i)).card:ℚ) <
      2+(y-x)/Δ+100*((n:ℚ)-m)/b := by
  have sub : T.image (fun i => stamp Δ b (u i) (v i)) ⊆
      Icc (stamp Δ b x m) (stamp Δ b y n) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨l,r,h,k⟩ := bounds i hi
    exact mem_Icc.mpr ⟨stamp_mono pd pb l h,stamp_mono pd pb r k⟩
  have le := card_le_card sub
  rw [Nat.card_Icc] at le
  refine lt_of_le_of_lt (by exact_mod_cast le :
    ((T.image fun i => stamp Δ b (u i) (v i)).card:ℚ) ≤
      ((stamp Δ b y n+1-stamp Δ b x m:ℕ):ℚ)) ?_
  rw [Nat.cast_sub (Nat.le_succ_of_le (stamp_mono pd pb xy mn)),Nat.cast_succ]
  linarith only [stamp_span (m := m) (n := n) (x := x) pd pb ny]

end Polylog.Motion
