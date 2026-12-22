import Polylog.ModelDecision
import Polylog.ModelHeight
import Polylog.MeshBits

namespace Polylog.Shared.LP
open Finset Work
variable {V I J : Type} {k d m : ℕ}

namespace Model
variable [DecidableEq V] [DecidableEq I] (D : Model V I)

def denseDigits (n a h : ℕ) := (allowanceRows n + 2*a + 1)*(h+1)

theorem dense {n : ℕ} (ht : LightRows k (retainPrice (D.build m) D.price))
    (rows : Short (allowanceRows n) D.rows)
    (coord : ∀ i, (D.coord i).width ≤ 1) :
    D.DenseHeight m (denseDigits n D.order.length k) := by
  let w := allowanceRows n + 2*D.order.length
  have wid : Short w (retainPrice (D.build m) D.price) :=
    D.short_matrix m rows (by unfold allowanceRows; omega) coord
  have h : w*(k+1) ≤ denseDigits n D.order.length k :=
    Nat.mul_le_mul_right _ (Nat.le_succ w)
  have hk : k ≤ denseDigits n D.order.length k :=
    (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos w))
  refine ⟨?_,D.light_price.1.mono (Nat.zero_le _),?_⟩
  · intro i
    obtain ⟨b,a⟩ := matrix_height wid ht i
    exact ⟨b.mono hk,fun v => (a v).mono h⟩
  · intro v
    exact (coalesce v _ D.price_width D.light_price.2).mono
      ((Nat.mul_le_mul (show D.order.length ≤ w by unfold w; omega)
        (show 0+1 ≤ k+1 by omega)).trans h)

end Model

variable [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard] {B : ℚ}

theorem Numbers.dense_main (h : Numbers k G B) (T : Net V) (bound : m ≤ 2^d) :
    let D := mainModel G B T
    D.DenseHeight m (Model.denseDigits (Fintype.card V) (G.verts.card^2)
      (matrixDigits (rowDigits (Fintype.card V) k) d)) := by
  let D := mainModel G B T
  have rows : Short (allowanceRows (Fintype.card V)) D.rows :=
    Short.append (short_root G B) (short_encode G B _)
  have len : D.order.length = G.verts.card^2 := by
    change (G.verts.sort ×ˢ G.verts.sort).length = _
    rw [List.length_product,length_sort,pow_two]
  have ok := D.dense (h.main T bound) rows (fun _ => le_rfl)
  rw [len] at ok
  exact ok

theorem JointNumbers.dense_many [DecidableEq J] {A : Form V J} (h : JointNumbers k A)
    (Y : Finset V) (order : List ↥A.I) (T : ↥A.I → Net V) (bound : m ≤ 2^d) :
    let D := manyModel A Y order T
    D.DenseHeight m (Model.denseDigits (Fintype.card V) (Y.card*(order.length*Y.card))
      (matrixDigits (rowDigits (Fintype.card V) k) d)) := by
  let D := manyModel A Y order T
  have rows : Short (allowanceRows (Fintype.card V)) D.rows := by
    apply Short.append (short_header A Y)
    exact Short.flat fun i => short_part A i (order.idxOf i) ((T i).emit Y 0 1)
  have len : D.order.length = Y.card*(order.length*Y.card) := by
    change (Y.sort ×ˢ ((order.map Subtype.val) ×ˢ Y.sort)).length = _
    rw [List.length_product,List.length_product,length_sort,List.length_map]
  have coord (p) : (D.coord p).width ≤ 1 := by
    simp only [D,manyModel]
    split <;> simp
  have ok := D.dense (h.many Y order T bound) rows coord
  rw [len] at ok
  exact ok

theorem root_input (h : Units.InputHeight G k) (full : G.verts = univ)
    {j b : ℕ} (hj : j ≤ Units.hi G) (sz : 0 < G.verts.card) (pos : 0 < b) (T : Net V) :
    let S := chooseScale G.verts.card b
    let D := mainModel G (j/Units.den G) T
    D.DenseHeight S.meshSize (Model.denseDigits (Fintype.card V) (G.verts.card^2)
      (matrixDigits (rowDigits (Fintype.card V) (Units.endDigits G k)) (S.L*(S.ν+157)))) :=
  (of_full_input h full hj).dense_main T (choose_valid sz pos).mesh_digits

end Polylog.Shared.LP
