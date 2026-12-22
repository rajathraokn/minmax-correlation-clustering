import Polylog.BlockHeight

namespace Polylog.Shared.LP
open Finset Aff
variable {V I J : Type} {k d m : ℕ}

def matrixDigits (k d : ℕ) := k + 8*d + 5

namespace Model
variable [DecidableEq I] (D : Model V I)

theorem light_price : Light 0 D.price := by
  suffices ∀ l, Light 0 (addTerms D.q l) from this _
  intro l
  induction l with
  | nil => exact Light.lit (Height.zero _)
  | cons i l ih =>
    rw [addTerms]
    constructor
    · change Height 0 (0+(addTerms D.q l).constant)
      rw [zero_add]
      exact ih.1
    · intro t h
      rcases List.mem_append.mp h with left|right
      · exact (Light.mass _).2 _ left
      · exact ih.2 _ right

theorem light_tangent (coord : ∀ i, Light 0 (D.coord i)) (bound : m ≤ 2^d)
    (i : I) (j : ℕ) (hj : j ≤ m) :
    LightRows (matrixDigits k d) (D.tangent m i j) := by
  have a : Height (d+d) ((j:ℚ)/m) := by
    rw [div_eq_mul_inv]
    exact (Height.natural (hj.trans bound)).mul (Height.reciprocal bound)
  have two : Height 1 2 := by unfold Height; decide
  have sq : Height (d+d+(d+d)) (((j:ℚ)/m)^2) := by rw [pow_two]; exact a.mul a
  exact LightRows.le ((Light.times (two.mul a) ((coord i).moved (slot 0))).sub (Light.lit sq))
    (Light.mass _) (by unfold matrixDigits; omega)

theorem light_matrix (rows : LightRows k D.rows) (coord : ∀ i, Light 0 (D.coord i))
    (bound : m ≤ 2^d) :
    LightRows (matrixDigits k d) (retainPrice (D.build m) D.price) := by
  apply LightRows.append
  · apply LightRows.append ((LightRows.moved _ rows).mono (by unfold matrixDigits; omega))
    apply LightRows.flat
    intro i _
    apply LightRows.flat
    intro j hj
    exact D.light_tangent coord bound i j (Nat.le_of_lt_succ (List.mem_range.mp hj))
  · exact LightRows.le D.light_price D.light_price (by unfold matrixDigits; omega)

end Model

variable [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard] {B : ℚ}

theorem Numbers.main (h : Numbers k G B) (T : Net V) (bound : m ≤ 2^d) :
    let D := mainModel G B T
    LightRows (matrixDigits (rowDigits (Fintype.card V) k) d) (retainPrice (D.build m) D.price) :=
  Model.light_matrix (mainModel G B T) (LightRows.append h.root (h.encode _))
    (fun p => Light.entry 0 p.1 p.2) bound

theorem JointNumbers.many [DecidableEq J] {A : Form V J} (h : JointNumbers k A)
    (Y : Finset V) (order : List ↥A.I) (T : ↥A.I → Net V) (bound : m ≤ 2^d) :
    let D := manyModel A Y order T
    LightRows (matrixDigits (rowDigits (Fintype.card V) k) d) (retainPrice (D.build m) D.price) := by
  let D := manyModel A Y order T
  have coord (p) : Light 0 (D.coord p) := by
    simp only [D,manyModel]
    split
    · exact Light.entry _ _ _
    · exact Light.lit (Height.zero _)
  exact D.light_matrix (h.rows Y order T) coord bound

omit [DecidableRel G.hard] [LinearOrder V] in
theorem of_full_input (h : Units.InputHeight G k) (full : G.verts = univ)
    {j : ℕ} (hj : j ≤ Units.hi G) :
    Numbers (Units.endDigits G k) G (j/Units.den G) := by
  have le : k ≤ Units.endDigits G k := by unfold Units.endDigits; omega
  have mem (u : V) : u ∈ G.verts := by simp [full]
  exact ⟨fun u v => (h u (mem u) v (mem v)).1.mono le,
    fun u v => (h u (mem u) v (mem v)).2.mono le,h.budget hj⟩

end Polylog.Shared.LP
