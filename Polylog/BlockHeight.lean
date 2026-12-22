import Polylog.AffineHeight

namespace Polylog.Shared.LP
open Finset Aff
variable {V J : Type} [LinearOrder V] [Fintype V] {G : Graph V} {B : ℚ} {k : ℕ}

def meanDigits (n : ℕ) := n+n+n*(n*(0+1)+1)

theorem Light.average (i : ℕ) (A D : Finset V) :
    Light (meanDigits (Fintype.card V)) (Aff.average i A D) := by
  let n := Fintype.card V
  have cap (S : Finset V) : S.card ≤ 2^n :=
    (card_le_univ S).trans Nat.lt_two_pow_self.le
  have h : A.card*D.card ≤ 2^(n+n) := by
    rw [pow_add]
    exact Nat.mul_le_mul (cap A) (cap D)
  rw [Aff.average,← Nat.cast_mul]
  exact times (Height.reciprocal h) (total A fun u _ => total D fun v _ => entry i u v)

theorem Light.inside (i : ℕ) (q : Query V) :
    let a := meanDigits (Fintype.card V)
    Light (a+a+1) (LP.inside i q) :=
  (average i q.A q.A).add (average i q.D q.D)

def rowDigits (n k : ℕ) :=
  100 + 4*meanDigits n + 4*k + n*(k+1) + n*(k+(k+1)+1+1) + n*(n+1)

structure Numbers (k : ℕ) (G : Graph V) (B : ℚ) : Prop where
  pos : ∀ u v, Height k (G.pos u v)
  neg : ∀ u v, Height k (G.neg u v)
  budget : Height k B

theorem hundred : Height 7 100 := by unfold Height; decide
theorem hundredth : Height 7 (1/100) := by
  rw [one_div]
  exact_mod_cast Height.reciprocal (n := 100) (k := 7) (by decide)
theorem nineTenths : Height 8 (9/10) := by
  rw [div_eq_mul_inv]
  have h : Height 4 (10:ℚ)⁻¹ := by
    exact_mod_cast Height.reciprocal (n := 10) (k := 4) (by decide)
  exact (show Height 4 9 by unfold Height; decide).mul h

theorem light_edge (k i j : ℕ) (q : Query V) :
    LightRows (rowDigits (Fintype.card V) k) (edge i j q) := by
  unfold edge rowDigits
  repeat' first | with_reducible apply LightRows.append | with_reducible apply LightRows.each | with_reducible intro
  · exact LightRows.le (Light.lit (Height.zero 0)) (Light.mass _) (by omega)
  · exact LightRows.le (Light.mass _) (Light.mass _) (by omega)
  · exact LightRows.le ((Light.average _ _ _).sub
      (Light.times hundred (Light.inside _ _))) (Light.mass _) (by omega)
  · exact LightRows.le (Light.entry _ _ _) (Light.entry _ _ _) (by omega)
  · exact LightRows.le (Light.times nineTenths (Light.mass _)) (Light.average _ _ _) (by omega)
  · exact LightRows.le (Light.inside _ _) (Light.times hundredth (Light.mass _)) (by omega)

variable (input : Numbers k G B)
include input

theorem Numbers.base (i : ℕ) (Y : Finset V) :
    LightRows (rowDigits (Fintype.card V) k) (LP.base G B i Y) := by
  unfold LP.base rowDigits
  repeat' first | with_reducible apply LightRows.append | with_reducible apply LightRows.each | with_reducible intro
  · exact LightRows.le (Light.lit (Height.zero 0)) (Light.mass _) (by omega)
  · exact LightRows.le (Light.lit (Height.zero 0)) (Light.entry _ _ _) (by omega)
  · exact LightRows.le (Light.entry _ _ _) (Light.mass _) (by omega)
  · exact LightRows.eq (Light.entry _ _ _) (Light.lit (Height.zero 0)) (by omega)
  · exact LightRows.eq (Light.entry _ _ _) (Light.entry _ _ _) (by omega)
  · exact LightRows.le (Light.entry _ _ _) ((Light.entry _ _ _).add (Light.entry _ _ _)) (by omega)
  · exact LightRows.le (Light.total Y fun _ _ => Light.times (input.pos _ _) (Light.entry _ _ _))
      (Light.times input.budget (Light.mass _)) (by simp only [add_zero]; omega)

theorem Numbers.encode (l : List (Clause V)) :
    LightRows (rowDigits (Fintype.card V) k) (LP.encode G B l) := by
  apply LightRows.flat
  intro c _
  cases c with
  | base i Y => exact input.base i Y
  | edge i j q => exact light_edge k i j q

omit [Fintype V] [LinearOrder V] in
theorem Numbers.weight (u v : V) :
    Light (k+(k+1)+1) ((times (G.pos u v) (entry 0 u v)).add
      (times (G.neg u v) ((lit 1).sub (entry 0 u v)))) :=
  (Light.times (input.pos u v) (Light.entry _ _ _)).add
    (Light.times (input.neg u v) ((Light.lit (Height.one 0)).sub (Light.entry _ _ _)))

theorem Numbers.root [DecidableRel G.hard] :
    LightRows (rowDigits (Fintype.card V) k) (LP.root G B) := by
  unfold LP.root rowDigits
  repeat' first | with_reducible apply LightRows.append | with_reducible apply LightRows.each | with_reducible intro
  · exact LightRows.eq (Light.mass _) (Light.lit (Height.one 0)) (by omega)
  · exact LightRows.le (Light.total G.verts fun _ _ => input.weight _ _) (Light.lit input.budget)
      (by omega)
  · exact LightRows.eq (Light.entry _ _ _) (Light.lit (Height.one 0)) (by omega)

end Polylog.Shared.LP

namespace Polylog.Shared.LP
open Finset Aff
variable {V J : Type} [LinearOrder V] [Fintype V] {A : Form V J} {k : ℕ}

structure JointNumbers (k : ℕ) (A : Form V J) : Prop where
  input : Numbers k A.G A.B
  radius : Height k A.E
  price : Height k A.b

variable (h : JointNumbers k A)
include h

omit [LinearOrder V] [Fintype V] in
theorem JointNumbers.excess (u v : V) : Light (2+k+1) (LP.excess A u v) := by
  unfold LP.excess
  split
  · have c : Height 2 3 := by unfold Height; decide
    exact ((Light.entry _ _ _).sub (Light.lit (c.mul h.radius))).mono (by omega)
  · exact Light.lit (Height.zero _)

omit [LinearOrder V] [Fintype V] in
theorem JointNumbers.bound : Height (k+k+k+7) (A.b^2*A.E/100) := by
  rw [pow_two,div_eq_mul_inv]
  exact ((h.price.mul h.price).mul h.radius).mul (by simpa only [one_div] using hundredth)

theorem JointNumbers.header (Y : Finset V) :
    LightRows (rowDigits (Fintype.card V) k) (LP.header A Y) := by
  unfold LP.header costRows rowDigits
  repeat' first | with_reducible apply LightRows.append | with_reducible apply LightRows.each | with_reducible intro
  · exact LightRows.le (Light.lit (Height.zero 0)) (Light.entry _ _ _) (by omega)
  · exact LightRows.le (Light.entry _ _ _) (Light.lit (Height.one 0)) (by omega)
  · exact LightRows.le (Light.total Y fun _ _ => Light.times (h.input.pos _ _) (Light.entry _ _ _))
      (Light.lit h.input.budget) (by simp only [add_zero]; omega)
  · exact LightRows.le (Light.lit (Height.zero 0)) (Light.entry _ _ _) (by omega)
  · exact LightRows.le (h.excess _ _) (Light.entry _ _ _) (by omega)
  · exact LightRows.le (Light.total A.T fun _ _ => Light.total A.T fun _ _ => Light.entry _ _ _)
      (Light.lit h.bound) (by simp only [Nat.zero_add,mul_one]; omega)

theorem JointNumbers.part (i : ↥A.I) (p : ℕ) (L : List (Clause V)) :
    LightRows (rowDigits (Fintype.card V) k) (LP.part A i p L) := by
  have c : Height 7 128 := by unfold Height; decide
  unfold LP.part rowDigits
  dsimp only
  repeat' first | with_reducible apply LightRows.append | with_reducible apply LightRows.each | with_reducible intro
  · exact LightRows.moved _ (h.input.encode L)
  · exact LightRows.eq (Light.mass _) (Light.lit (Height.one 0)) (by omega)
  · exact LightRows.le (Light.lit nineTenths) (Light.average _ _ _) (by omega)
  · exact LightRows.le (Light.inside _ _) (Light.lit hundredth) (by omega)
  · exact LightRows.le (Light.times (c.mul h.radius) (Light.entry _ _ _)) (Light.entry _ _ _) (by omega)

theorem JointNumbers.rows [DecidableEq J] (Y : Finset V) (order : List ↥A.I)
    (T : ↥A.I → Net V) :
    LightRows (rowDigits (Fintype.card V) k) (manyModel A Y order T).rows :=
  LightRows.append (h.header Y) (LightRows.flat fun i _ =>
    h.part i (order.idxOf i) ((T i).emit Y 0 1))

end Polylog.Shared.LP
