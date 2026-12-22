import Polylog.Samples

/-! A reader can compute a complete page from scale information,
an old history per radius, and the per-query retained forests. -/
namespace Polylog.Fund.Schedule
open Anchor Shared Motion Work Finset
variable {V : Type} [LinearOrder V] [Fintype V] {D : Schedule V} {r : Request V} {P : Plan V}

structure Source (D : Schedule V) (r : Request V) (P : Plan V) where
  align : D.Aligned r P
  old : ∀ j, (D.series r).active j → D.Current r P j
  samples : ℕ → Samples V

namespace Source
variable (U : Source D r P)

def base (j : ℕ) := D.seed U.align.params.params j

omit [Fintype V] in
include U in
theorem scene_valid (j : ℕ) (live : (D.series r).active j) :
    (D.scene r j).Valid P.G P.B := (U.align.observed (U.old j live)).1

def level (j : ℕ) :=
  if h : (D.series r).active j then (U.samples j).build (U.base j) (U.scene_valid j h)
  else none

def prepare := D.load r (U.base 0) U.level

def Sound := ∀ j, ∀ h : (D.series r).active j,
  (U.samples j).Sound (U.base j) (U.scene_valid j h) P.L

variable {U} (ok : U.Sound)
include ok

theorem Sound.entry (j : ℕ) (live : (D.series r).active j)
    (A : Table V) (eq : U.level j = some A) : D.Entry r P j A := by
  rw [level,dite_eq_left live,Samples.build] at eq
  split at eq
  next yes =>
    obtain rfl := Option.some.inj eq
    refine ⟨?_,rfl,rfl,rfl,rfl⟩
    exact ((ok j live).frozen yes (U.align.observed (U.old j live)).2
      (U.align.params.quota j) (D.seed_width U.align.params.params j) rfl).compact
  next => cases eq

theorem Sound.page {M : Page V} (eq : U.prepare = .ok M) : M.Matches P r :=
  U.align.loaded U.old ok.entry eq

theorem Sound.failed {j : ℕ} (eq : U.prepare = .error j) :
    ∃ h : (D.series r).active j,
      (U.samples j).answer (U.base j) (U.scene_valid j h) = none := by
  obtain ⟨live,no⟩ := load_error eq
  rw [level,dite_eq_left live] at no
  exact ⟨live,((ok j live).install no .empty (Subset.refl _)).1⟩

end Source
end Polylog.Fund.Schedule
