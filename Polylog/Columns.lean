import Polylog.Widths

namespace Polylog.Shared.LP
open Finset Aff
variable {V I J : Type}

namespace Model
variable [DecidableEq I] (D : Model V I)

theorem price_width : D.price.width ≤ D.order.length := by
  have eq (l : List I) : (addTerms D.q l).width = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [addTerms,ih,q,Nat.add_comm]
  rw [price,eq]
  exact (List.dedup_sublist D.order).length_le

theorem short_matrix {k : ℕ} (m : ℕ) (rows : Short k D.rows) (two : 2 ≤ k)
    (coord : ∀ i, (D.coord i).width ≤ 1) :
    Short (k+2*D.order.length) (retainPrice (D.build m) D.price) := by
  apply Short.append
  · apply Short.weaken _ (Nat.le_add_right k _)
    apply Short.append (Short.moved _ rows)
    apply Short.flat
    intro i
    apply Short.flat
    intro j
    apply Short.le
    simp only [q,w_times,w_move,w_mass,w_lit,w_sub]
    have := coord i
    omega
  · apply Short.le
    have := D.price_width
    omega

end Model

variable [LinearOrder V] [Fintype V] (G : Graph V) (B : ℚ)

theorem root_columns [DecidableRel G.hard] (T : Net V) (m : ℕ) :
    let D := mainModel G B T
    (columns (retainPrice (D.build m) D.price)).card ≤
      mainRows (Fintype.card V) T.size m * (allowanceRows (Fintype.card V) +
        2*G.verts.card^2) := by
  let D := mainModel G B T
  have rows : Short (allowanceRows (Fintype.card V)) D.rows :=
    Short.append (short_root G B) (short_encode G B _)
  have size : D.order.length = G.verts.card^2 := by
    change (G.verts.sort ×ˢ G.verts.sort).length = _
    rw [List.length_product,length_sort,pow_two]
  have ok := D.short_matrix m rows (by unfold allowanceRows; omega) (fun _ => le_rfl)
  rw [size] at ok
  exact ok.support.trans (Nat.mul_le_mul_right _ (main_bound G B T m))

variable [DecidableEq J] (A : Form V J) (Y : Finset V)

theorem joint_columns (order : List ↥A.I) (T : ↥A.I → Net V)
    (k m : ℕ) (size : ∀ i, (T i).size ≤ k) :
    let D := manyModel A Y order T
    (columns (retainPrice (D.build m) D.price)).card ≤
      jointRows (Fintype.card V) Y.card A.T.card order.length k m *
        (allowanceRows (Fintype.card V) + 2*(Y.card*(order.length*Y.card))) := by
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
  have ok := D.short_matrix m rows (by unfold allowanceRows; omega) coord
  rw [len] at ok
  exact ok.support.trans (Nat.mul_le_mul_right _ (many_bound A Y order T k m size))

end Polylog.Shared.LP
