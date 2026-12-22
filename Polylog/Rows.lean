import Polylog.Reset

/-! A row includes every column of every normalized metric. The
number of query indices can change the dimension of the optimizer
but no longer occurs in the marking threshold or the capacity bound. -/
namespace Polylog.Motion
open Finset
variable {V A I : Type} {T : Finset V} {B : Finset A} {N L b : ℕ}
    {f : ℕ → V × A → ℚ} {z η : ℚ}

def marked (T : Finset V) (B : Finset A) (f : ℕ → V × A → ℚ)
    (N b : ℕ) (z : ℚ) : Finset V :=
  T.filter fun v => ∃ t ∈ range (N+1),
    (b:ℚ)*z^2/10000 < ∑ a ∈ B, (f t (v,a)-f 0 (v,a))^2

theorem marked_grows {M : ℕ} (le : N ≤ M) :
    marked T B f N b z ⊆ marked T B f M b z := by
  intro u hu
  obtain ⟨mem,i,hi,lt⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem,i,mem_range.mpr
    (lt_of_lt_of_le (mem_range.mp hi) (Nat.succ_le_succ le)),lt⟩

theorem marked_bound (c : ℕ → ℚ) (hl : 0 < L) (hb : 0 < b) (hz : 0 < z)
    (en : 0 ≤ η) (size : T.card ≤ 2^L) (small : 2^L*η ≤ allowance b z L)
    (clock : ∀ i j, i ≤ j → j ≤ N →
       energy (T ×ˢ B) f i (fun _ => j) ≤ c j-c i + η)
    (span : ∀ i ≤ N, c i - c 0 ≤ allowance b z L) :
    100*(marked T B f N b z).card < b := by
  refine sparse hl hb hz small (witnesses T B _ (filter_subset _ _) f c N L η
    _ _ en size clock span ?_)
  intro v hv
  obtain ⟨_,i,hi,lt⟩ := mem_filter.mp hv
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),lt.le⟩

theorem unmarked {v : V} (hv : v ∈ T) (good : v ∉ marked T B f N b z)
    {t : ℕ} (ht : t ≤ N) :
    ∑ a ∈ B, (f t (v,a)-f 0 (v,a))^2 ≤ (b:ℚ)*z^2/10000 :=
  not_lt.mp fun lt => good (mem_filter.mpr ⟨hv,t,mem_range.mpr (Nat.lt_succ_of_le ht),lt⟩)

theorem slice {J : Finset I} {Y : Finset V} {v : V}
    {x : ℕ → V × (I × V) → ℚ} (hv : v ∈ T)
    (good : v ∉ marked T (J ×ˢ Y) x N b z) {i : I} (hi : i ∈ J)
    {t : ℕ} (ht : t ≤ N) :
    ∑ u ∈ Y, (x t (v,i,u)-x 0 (v,i,u))^2 ≤ (b:ℚ)*z^2/10000 := by
  have row := unmarked hv good ht
  rw [sum_product] at row
  exact (single_le_sum (f := fun j => ∑ u ∈ Y, (x t (v,j,u)-x 0 (v,j,u))^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hi).trans row

/-- Ignoring other rows or columns of the optimizer can only lower the energy. -/
theorem restrict {S : Finset (V × A)} (sub : T ×ˢ B ⊆ S) {i j : ℕ} {a : ℚ}
    (h : energy S f i (fun _ => j) ≤ a) : energy (T ×ˢ B) f i (fun _ => j) ≤ a :=
  (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans h

end Polylog.Motion

