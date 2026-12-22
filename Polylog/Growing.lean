import Polylog.Feed

/-! Inside one address epoch the old and joint histories may be
sampled at different rates. Both child domains grow by inclusion. -/
namespace Polylog.Anchor.Table
open Finset Motion Shared
variable {V : Type} [DecidableEq V] (A : Table V)
    {Y₀ Y Z : Finset V} {order : List V} {f : ℕ → V × V → ℚ}
    {i j k l K : ℕ} {ρ : ℚ}

def refresh (k : ℕ) (t : Matrix V) := { A with N := k, t := t }

theorem growing (yz : Y ⊆ Z) (ij : i ≤ j) (kl : k ≤ l) (s t : Matrix V) :
    let F := observed Y₀ Y order f i K ρ
    let G := observed Y₀ Z order f j K ρ
    (A.refresh k s).exceptions F ⊆ (A.refresh l t).exceptions G := by
  intro F G
  apply union_subset_union
  · apply union_subset_union
    · apply union_subset_union
      · intro u hu
        exact mem_sdiff.mpr ⟨yz (mem_sdiff.mp hu).1,(mem_sdiff.mp hu).2⟩
      · exact marked_grows ij
    · exact Subset.refl _
  · exact marked_grows kl

theorem window_grows (yz : Y ⊆ Z) (ij : i ≤ j) (kl : k ≤ l) (s t : Matrix V) (c : V) :
    let F := observed Y₀ Y order f i K ρ
    let G := observed Y₀ Z order f j K ρ
    let U := A.refresh k s
    let W := A.refresh l t
    ∀ a : Index F c × ℕ,
      (U.bank F c).domain (U.exceptions F) a ⊆ (W.bank G c).domain (W.exceptions G) a := by
  intro F G U W a
  exact union_subset_union (Subset.refl _) (A.growing yz ij kl s t)

theorem subset_current {F : Scene V} {G : Graph V} {B : ℚ} (p : F.Valid G B)
    (exc : F.exc ⊆ F.Y) : A.exceptions F ⊆ F.Y := by
  apply union_subset
  · exact union_subset exc ((filter_subset ..).trans p.grows)
  · exact (filter_subset ..).trans p.grows

end Polylog.Anchor.Table
