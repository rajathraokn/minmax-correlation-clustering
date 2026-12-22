import Polylog.Prepare
import Mathlib.Data.Finset.Max

/-! Recover the start of the current epoch from the history itself.
The final time is always a candidate, even on a singleton history. -/
namespace Polylog.Motion
open Finset
variable (f : ℕ → ℕ) (n : ℕ)

def matchesEnd := (range (n+1)).filter fun i => f i = f n

theorem mem_matchesEnd (i : ℕ) : i ∈ matchesEnd f n ↔ i ≤ n ∧ f i = f n := by
  simp only [matchesEnd,mem_filter,mem_range,Nat.lt_succ_iff]

def recent := (matchesEnd f n).min' ⟨n,(mem_matchesEnd f n n).mpr ⟨le_rfl,rfl⟩⟩

theorem recent_spec : recent f n ≤ n ∧ f (recent f n) = f n :=
  (mem_matchesEnd f n _).mp (min'_mem _ _)

theorem recent_le {i : ℕ} (le : i ≤ n) (eq : f i = f n) : recent f n ≤ i :=
  min'_le _ _ ((mem_matchesEnd f n i).mpr ⟨le,eq⟩)

theorem recent_same {g : ℕ → ℕ} {m : ℕ} (le : n ≤ m)
    (past : ∀ i ≤ n, g i = f i) (same : g m = f n) : recent g m = recent f n := by
  obtain ⟨h,e⟩ := recent_spec f n
  have b := recent_le g m (h.trans le) ((past _ h).trans (e.trans same.symm))
  exact le_antisymm b (recent_le f n (b.trans h)
    ((past _ (b.trans h)).symm.trans ((recent_spec g m).2.trans same)))

theorem recent_reset (mono : ∀ i ≤ n, f i ≤ f n) (up : f n < f (n+1)) :
    recent f (n+1) = n+1 := by
  obtain ⟨h,e⟩ := recent_spec f (n+1)
  exact le_antisymm h (Nat.succ_le_of_lt (lt_of_not_ge fun hn =>
    (ne_of_lt ((mono _ hn).trans_lt up)) e))

end Polylog.Motion
