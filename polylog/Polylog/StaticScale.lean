import Polylog.GreedyFlags
import Polylog.BoxOptimization

/-! Scale *all* questions at the maximum price. The left-hand side
then depends only on the chosen equalities. Changing the price edits
just one integer on the right, even when the cap is zero. -/
namespace Polylog.Exact.Faces.Program
open Finset
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (P : Program I K) (M : ℕ)

def fixed (s : Finset (I ⊕ K)) (j : ℕ) :=
  (P.question (denLimit I K M) s j).rescale (boxScale I K M (cutoff I K M))

theorem fixed_right (s : Finset (I ⊕ K)) (j : ℕ) (le : j ≤ cutoff I K M)
    (i : Index I K) :
    |(P.fixed M s j).rhs i| ≤ |(P.box M s (cutoff I K M)).rhs i| := by
  rcases i with r|⟨b,i⟩|u
  · exact le_rfl
  · cases b <;> exact le_rfl
  · change |(j:ℤ)| ≤ |(cutoff I K M:ℤ)|
    simpa only [abs_of_nonneg (Int.natCast_nonneg _)] using (Int.ofNat_le.mpr le)

variable {M} (size : P.Small M)
include size

theorem fixed_bits {e : ℕ} (ht : M ≤ 2^e)
    (s : Finset (I ⊕ K)) (j : ℕ) (le : j ≤ cutoff I K M) :
    (P.fixed M s j).Height (2^boxBits (Fintype.card (I ⊕ K)) (Fintype.card K)
      (Fintype.card (Index I K ⊕ K)) e) := by
  have b := P.question_bits size ht s (cutoff I K M) le_rfl
  exact ⟨b.1,fun i => (P.fixed_right M s j le i).trans (b.2 i)⟩

theorem fixed_equiv (s : Finset (I ⊕ K)) (j : ℕ) (le : j ≤ cutoff I K M) :
    (P.fixed M s j).Cube ↔ (P.box M s j).Cube := by
  let c := cutoff I K M
  let D := denLimit I K M
  have one : 1 ≤ magnitude I K M c := by
    have := size.one
    unfold magnitude
    omega
  have b := P.question_height size D s j
  have big : ((M+D^2*M+j : ℕ) : ℤ) ≤ ((magnitude I K M c : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (Nat.add_le_add_left le _)
  have ht : (P.question D s j).Height (magnitude I K M c) :=
    ⟨fun i k => (b.1 i k).trans big,fun i => (b.2 i).trans big⟩
  exact ((P.question D s j).cube_iff ht one).trans
    ((P.question_iff D s j).trans (P.box_correct size s j).symm)

variable (order : List (I ⊕ K)) (oracle : Question (Index I K) K → Bool)

theorem scan_fixed (ok : ∀ q, oracle q = true ↔ q.Cube) :
    scanOffers order (fun s j => oracle (P.fixed M s j)) (cutoff I K M) =
      (P.report order oracle M).1 := by
  let ask : Queries I K := fun s j => oracle (P.box M s j)
  have test : Tests P.row P.cost (denLimit I K M) ask :=
    fun s j => (ok _).trans (P.box_correct size s j)
  have inc : Increasing ask := by
    intro i j le yes
    obtain ⟨x,hx,t⟩ := (test ∅ i).mp yes
    exact (test ∅ j).mpr ⟨x,hx,t.trans (Nat.cast_le.mpr le)⟩
  have agree (s) (j) (le : j ≤ cutoff I K M) : oracle (P.fixed M s j) = ask s j :=
    Bool.eq_iff_iff.mpr ((ok _).trans ((P.fixed_equiv size s j le).trans (ok _).symm))
  exact (scan_agree agree order).trans ((scanOffers_eq order ask inc _).trans
    (selectLog_spec order ask (cutoff I K M)).1.symm)

end Polylog.Exact.Faces.Program
