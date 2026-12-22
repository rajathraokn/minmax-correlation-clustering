import Polylog.JointHistory
import Polylog.Advance

/-! A failed call can be replayed directly at the supplier. Its
forest update remains effective across arbitrary intervening enlargements
and transfers, even when the supplier serves a larger domain. -/
namespace Polylog.Anchor.Table
open Finset Shared Motion Shared.LP
variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V} {B : ℚ}
    (A : Table V) (p : F.Valid G B) (Z : Finset V) (T : A.PairId F → Net V)
    (P : Net V) (m : ℕ)

def attempt := (manyModel (A.form p) Z (A.pairOrder F) T).run m
def repair := Net.splice (A.issue p) Z T P (A.pairOrder F)

omit [Fintype V] in
theorem repair_step {W : Finset V} (sub : F.Y₀ ⊆ Z) (grow : Z ⊆ W)
    (ok : ∀ i, Net.Legal G B Z (T i)) :
    Net.Step G B W P W (A.repair p Z T P) :=
  Net.install (q := A.issue p) (T := T) (l := A.pairOrder F)
    (A.valid_packet p (fun i => (T i).model G B Z) (fun i => (T i).size) sub ok) grow

attribute [local irreducible] Model.run Decision

theorem attempted (ok : ∀ i, Net.Legal G B Z (T i)) :
    Decision (Z ×ˢ ((A.pairs F) ×ˢ Z)) m
      ((A.form p).space Z (fun i => (T i).model G B Z)) (A.attempt p Z T m) := by
  have nn : 0 ≤ (A.form p).E := by
    change 0 ≤ F.radius/4096
    have := p.pos
    unfold Scene.radius
    positivity
  exact many_decision (A.form p) Z (A.pairOrder F) T m (A.covers p) nn ok

theorem retry {W R : Finset V} {Q : Net V}
    {Y : ℕ → Finset V} {f : ℕ → V × V → ℚ} {N b L : ℕ} {c : ℕ → ℚ} {η : ℚ}
    (sub : F.Y₀ ⊆ Z) (grow : Z ⊆ W)
    (base : Net.Legal G B W P) (ok : ∀ i, Net.Legal G B Z (T i))
    (fail : A.attempt p Z T m = none)
    (later : Net.Step G B W (A.repair p Z T P) R Q)
    (last : Q.model G B R 1 (fun u v => f N (u,v)))
    (run : Feed G B Y f N c η)
    (rows : F.Y₀ = Y 0) (baseline : F.d₀ = fun u v => f 0 (u,v))
    (hb : 0 < b) (mark : F.b = b) (hl : 0 < L)
    (size : (Y 0).card ≤ 2^L) (small : 2^L*η ≤ allowance b F.ρ L) :
    tag c Y b F.ρ L 0 < tag c Y b F.ρ L N := by
  have kept := later.keep _ _ last
  rw [repair,Net.splice_model] at kept
  exact A.advance p (K := fun i => (T i).model G B Z) (n := fun i => (T i).size)
    sub grow base ok ((A.attempted p Z T m ok).failed fail) kept
    run rows baseline hb mark hl size small

end Polylog.Anchor.Table
