import Polylog.Splice

/-! Local updates are enough to recover all earlier feasibility
constraints and the validity of the forest at every observation.
Any number of successful updates may separate two observations. -/
namespace Polylog.Shared.Net
variable {V I : Type} {G : Graph V} {B : ℚ} {Y Z W : Finset V}
    {P Q R : Net V}

abbrev Legal (G : Graph V) (B : ℚ) (Y : Finset V) (P : Net V) :=
  Built G B Y (P.model G B Y) P.size

structure Step (G : Graph V) (B : ℚ) (Y : Finset V) (P : Net V)
    (Z : Finset V) (Q : Net V) : Prop where
  grow : Y ⊆ Z
  legal : Legal G B Y P → Legal G B Z Q
  keep : ∀ m x, Q.model G B Z m x → P.model G B Y m x

theorem enlarge (sub : Y ⊆ Z) : Step G B Y P Z P :=
  ⟨sub,fun h => grow_built P G B Y sub h,fun _ _ h => ((resize sub).mp h).2⟩

theorem install {q : I → Query V} {T : I → Net V} {l : List I}
    (ok : (packet q Z T G B l).Valid G B Z) (sub : Z ⊆ Y) :
    Step G B Y P Y (splice q Z T P l) :=
  ⟨Finset.Subset.refl _,fun h => splice_built q Z T P G B Y l h ok sub,
    fun _ _ h => splice_keep q Z T P G B Y l h⟩

theorem Step.trans (h : Step G B Y P Z Q) (g : Step G B Z Q W R) :
    Step G B Y P W R :=
  ⟨h.grow.trans g.grow,fun b => g.legal (h.legal b),fun m x b => h.keep m x (g.keep m x b)⟩

/-- Only the initial forest and consecutive transitions are checked. -/
structure Path (G : Graph V) (B : ℚ) (N : ℕ) (D : ℕ → Finset V) (T : ℕ → Net V) : Prop where
  start : Legal G B (D 0) (T 0)
  next : ∀ i < N, Step G B (D i) (T i) (D (i+1)) (T (i+1))

namespace Path
variable {N : ℕ} {D : ℕ → Finset V} {T : ℕ → Net V}
    (p : Path G B N D T)
include p

theorem between {i j : ℕ} (le : i ≤ j) (endTime : j ≤ N) :
    Step G B (D i) (T i) (D j) (T j) := by
  induction j, le using Nat.le_induction with
  | base => exact enlarge (Finset.Subset.refl _)
  | succ j _ ih =>
    exact (ih (Nat.le_of_succ_le endTime)).trans (p.next _ endTime)

theorem legal {j : ℕ} (h : j ≤ N) : Legal G B (D j) (T j) :=
  (p.between (Nat.zero_le j) h).legal p.start

end Path
end Polylog.Shared.Net
