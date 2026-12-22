import Polylog.Feed

/-! No failure counter assumption. A failed optimizer followed by a
parent answer carrying the packet strictly advances the old epoch tag.
The supplying system can have a larger domain than this record. -/
namespace Polylog.Anchor.Table
open Finset Shared Motion
variable {V : Type} [DecidableEq V] {F : Scene V} {G : Graph V} {B : ℚ}
    (A : Table V) (p : F.Valid G B)
    {K : A.PairId F → System V} {n : A.PairId F → ℕ}
    {Z W : Finset V} {parent : System V} {k : ℕ}
    {Y : ℕ → Finset V} {f : ℕ → V × V → ℚ} {N b L : ℕ}
    {c : ℕ → ℚ} {η : ℚ}

theorem advance (sub : F.Y₀ ⊆ Z) (grow : Z ⊆ W)
    (base : Built G B W parent k) (ok : ∀ i, Built G B Z (K i) (n i))
    (failed : ¬((A.form p).space Z K).Nonempty)
    (kept : (A.packet p K n).transfer parent 1 (fun u v => f N (u,v)))
    (run : Feed G B Y f N c η)
    (rows : F.Y₀ = Y 0) (baseline : F.d₀ = fun u v => f 0 (u,v))
    (hb : 0 < b) (mark : F.b = b) (hl : 0 < L)
    (size : (Y 0).card ≤ 2^L) (small : 2^L*η ≤ allowance b F.ρ L) :
    tag c Y b F.ρ L 0 < tag c Y b F.ρ L N := by
  have pos := p.pos
  have pd : 0 < allowance b F.ρ L := by unfold allowance; positivity
  have mono := run.trace.mono 0 N (Nat.zero_le _) le_rfl
  have inc := run.grows 0 N (Nat.zero_le _) le_rfl
  have le : tag c Y b F.ρ L 0 ≤ tag c Y b F.ρ L N :=
    stamp_mono pd (by exact_mod_cast hb) mono (card_le_card inc)
  apply lt_of_le_of_ne le
  intro same
  have ep : Period Y N b F.ρ L c η := ⟨hl,hb,pos,run.grows,size,small,same⟩
  have seg : Segment (Y 0) (Y 0) f N b F.ρ L η c :=
    ep.segment run.trace (Subset.refl _) (by
      intro i hi
      have s := run.grows 0 i (Nat.zero_le _) hi
      exact product_subset_product s s)
  apply A.must_leave p K n sub grow base ok (fun h => failed
    (((A.form p).feasible_iff Z K).mpr h)) kept
  have close := seg.close
  rw [energy,sum_product] at close
  unfold Scene.Near
  rw [rows,baseline,mark]
  exact close

end Polylog.Anchor.Table

namespace Polylog.Motion
open Finset

/-- Each retry starts in a previously unused (level, stamp) pair.
Events at different levels may be arbitrarily interleaved. -/
theorem retry_bound {I : Type} [DecidableEq I] (levels : Finset I)
    (tagAt : I → ℕ → ℕ) (which : ℕ → I) (N : ℕ)
    (live : ∀ i < N, which i ∈ levels)
    (mono : ∀ j ∈ levels, ∀ i < N, tagAt j i ≤ tagAt j (i+1))
    (rise : ∀ i < N, tagAt (which i) i < tagAt (which i) (i+1)) :
    N + (∑ j ∈ levels, tagAt j 0) ≤ ∑ j ∈ levels, tagAt j N := by
  have h (i : ℕ) (hi : i ≤ N) :
      i + (∑ j ∈ levels, tagAt j 0) ≤ ∑ j ∈ levels, tagAt j i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt : i < N := hi
      have strict : (∑ j ∈ levels, tagAt j i) < ∑ j ∈ levels, tagAt j (i+1) :=
        sum_lt_sum (fun j hj => mono j hj i lt) ⟨which i,live i lt,rise i lt⟩
      have := ih lt.le
      omega
  exact h N le_rfl

end Polylog.Motion
