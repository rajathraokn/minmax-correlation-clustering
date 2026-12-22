import Polylog.CallTrace

/-! A fixed schedule for the price probes. With uncertainty r, offer
a discount of r - r/2. Whichever answer comes back, the remaining
uncertainty is at most r/2. The list depends only on the initial
cap, and its sum is exactly that cap. -/
namespace Polylog.Exact.Faces

def discounts : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,r => (r-r/2) :: discounts n (r/2)

def prices (cap : ℕ) := discounts (Nat.clog 2 (cap+1)) cap

theorem discounts_size (n r : ℕ) : (discounts n r).length = n := by
  induction n generalizing r <;> simp [discounts, *]

theorem discounts_sum (n r : ℕ) (short : r < 2^n) : (discounts n r).sum = r := by
  induction n generalizing r with
  | zero => rw [pow_zero] at short; simp only [discounts,List.sum_nil]; omega
  | succ n ih =>
    rw [pow_succ] at short
    rw [discounts,List.sum_cons,ih _ (by omega)]
    omega

theorem prices_sum (cap : ℕ) : (prices cap).sum = cap :=
  discounts_sum _ _ (Nat.le_pow_clog (by decide : 1 < 2) _)

def lowerPrice (test : ℕ → Bool) (j w : ℕ) :=
  if test (j-w) then j-w else j

theorem discounts_find {test : ℕ → Bool} {target : ℕ}
    (cut : ∀ i, test i = true ↔ target ≤ i) (n r j : ℕ)
    (short : r < 2^n) (lo : target ≤ j) (hi : j ≤ target+r) :
    (discounts n r).foldl (lowerPrice test) j = target := by
  induction n generalizing r j with
  | zero =>
    rw [pow_zero] at short
    rw [discounts,List.foldl_nil]
    omega
  | succ n ih =>
    rw [pow_succ] at short
    simp only [discounts,List.foldl_cons,lowerPrice,cut]
    split <;> apply ih <;> omega

variable {I K : Type} (ask : Queries I K)
def Increasing := ∀ j k, j ≤ k → ask ∅ j = true → ask ∅ k = true

theorem prices_search (inc : Increasing ask) (cap : ℕ) (ok : ask ∅ cap = true) :
    (prices cap).foldl (lowerPrice (ask ∅)) cap =
      (Budget.search (probe ask) (Nat.clog 2 (cap+1)) 0 cap ()).1 := by
  let t := (Budget.search (probe ask) (Nat.clog 2 (cap+1)) 0 cap ()).1
  have above := (probe_iff cap).mpr ok
  have best (j : ℕ) (yes : ask ∅ j = true) : ask ∅ t = true ∧ t ≤ j := by
    have low (i : ℕ) (no : probe ask i = none) : i < j := by
      by_contra! h
      rw [(probe_iff _).mpr (inc _ _ h yes)] at no
      contradiction
    have got := Budget.solve above j low
    exact ⟨(probe_iff _).mp got.1,got.2⟩
  have cut (i : ℕ) : ask ∅ i = true ↔ t ≤ i :=
    ⟨fun h => (best i h).2,fun le => inc _ _ le (best cap ok).1⟩
  exact discounts_find cut _ _ _ (Nat.le_pow_clog (by decide : 1 < 2) _)
    (best cap ok).2 (Nat.le_add_left ..)

end Polylog.Exact.Faces
