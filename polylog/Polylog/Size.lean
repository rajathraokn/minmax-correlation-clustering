import Polylog.Count

/-! Explicit row bounds on both inputs to the finite matrix solver,
including the row that retains the objective variables. -/
namespace Polylog.Shared.LP
open Finset
variable {V J I : Type} [LinearOrder V] [Fintype V]

def rowsFor (n k : ℕ) := (2*k+1)*unitRows n
def mainRows (n k m : ℕ) := 2+n+2*n^2 + rowsFor n k + n^2*(m+1) + 1
def jointRows (n y t r k m : ℕ) :=
  2*n^2+y+2*t^2+1 + r*(rowsFor n k+4+n^2) + y*(r*y)*(m+1) + 1

omit [LinearOrder V] [Fintype V] in
theorem matrix_length [DecidableEq I] (D : Model V I) (m : ℕ) :
    (retainPrice (D.build m) D.price).length =
      D.rows.length + D.order.length*(m+1) + 1 := by
  rw [retainPrice,List.length_append,le_size,Model.build_size]

theorem main_bound (G : Graph V) [DecidableRel G.hard] (B : ℚ) (T : Net V) (m : ℕ) :
    let D := mainModel G B T
    (retainPrice (D.build m) D.price).length ≤ mainRows (Fintype.card V) T.size m := by
  dsimp only
  rw [matrix_length,mainRows]
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · rw [mainModel,List.length_append]
    exact Nat.add_le_add (root_bound G B) (net_bound G B T G.verts)
  · apply Nat.mul_le_mul_right
    change (G.verts.sort ×ˢ G.verts.sort).length ≤ _
    rw [List.length_product,length_sort,pow_two]
    exact Nat.mul_le_mul (card_le_univ _) (card_le_univ _)

variable (A : Form V J) (Y : Finset V)

theorem header_size :
    (header A Y).length = 2*Fintype.card V^2 + Y.card + 2*A.T.card^2+1 := by
  simp only [header,costRows,List.length_append,each_size,le_size,
    sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  ring

theorem part_bound (i : ↥A.I) (j : ℕ) (T : Net V) {k : ℕ} (size : T.size ≤ k) :
    (part A i j (T.emit Y 0 1)).length ≤
      rowsFor (Fintype.card V) k+4+Fintype.card V^2 := by
  have cap := (net_bound A.G A.B T Y).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 size) 1))
  simp only [part,move,List.length_append,List.length_map,le_size,eq_size,each_size,
    sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,rowsFor,pow_two,mul_one]
  omega

theorem many_bound [DecidableEq J] (order : List ↥A.I) (T : ↥A.I → Net V)
    (k m : ℕ) (size : ∀ i, (T i).size ≤ k) :
    let D := manyModel A Y order T
    (retainPrice (D.build m) D.price).length ≤
      jointRows (Fintype.card V) Y.card A.T.card order.length k m := by
  dsimp only
  rw [matrix_length,jointRows]
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · rw [manyModel,joint,List.length_append,header_size]
    exact Nat.add_le_add le_rfl (flat_bound order _ _ fun i =>
      part_bound A Y i (order.idxOf i) (T i) (size i))
  · apply Nat.mul_le_mul_right
    change (Y.sort ×ˢ ((order.map Subtype.val) ×ˢ Y.sort)).length ≤ _
    rw [List.length_product,List.length_product,length_sort,List.length_map]

end Polylog.Shared.LP
