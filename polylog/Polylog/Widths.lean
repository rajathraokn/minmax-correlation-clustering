import Polylog.Width

namespace Polylog.Shared.LP
open Finset Aff
variable {V J : Type} [LinearOrder V] [Fintype V] (G : Graph V) (B : ℚ)

omit [LinearOrder V] in
theorem product_bound (S T : Finset V) : S.card*T.card ≤ Fintype.card V^2 := by
  rw [pow_two]
  exact Nat.mul_le_mul (card_le_univ _) (card_le_univ _)

theorem short_base (i : ℕ) (Y : Finset V) : Short (allowanceRows (Fintype.card V))
    (base G B i Y) := by
  have h := card_le_univ Y
  unfold base
  repeat' first | with_reducible apply Short.append | with_reducible apply Short.all | with_reducible apply Short.le | with_reducible apply Short.eq | intro
  all_goals
    simp only [w_entry,w_times,w_total,w_lit,w_add,w_mass,sum_const,nsmul_eq_mul,Nat.cast_id,
      allowanceRows]
    omega

theorem short_edge (i j : ℕ) (q : Query V) : Short (allowanceRows (Fintype.card V))
    (edge i j q) := by
  have aa := product_bound q.A q.A
  have ad := product_bound q.A q.D
  have dd := product_bound q.D q.D
  unfold edge
  repeat' first | with_reducible apply Short.append | with_reducible apply Short.all | with_reducible apply Short.le | intro
  all_goals
    simp only [inside,w_entry,w_times,w_average,w_lit,w_sub,w_add,w_mass,allowanceRows]
    omega

theorem short_encode (l : List (Clause V)) :
    Short (allowanceRows (Fintype.card V)) (encode G B l) := by
  apply Short.flat
  intro a
  cases a with
  | base i Y => exact short_base G B i Y
  | edge i j q => exact short_edge i j q

theorem short_root [DecidableRel G.hard] :
    Short (allowanceRows (Fintype.card V)) (root G B) := by
  have h := card_le_univ G.verts
  unfold root
  repeat' first | with_reducible apply Short.append | with_reducible apply Short.all | with_reducible apply Short.le | with_reducible apply Short.eq | intro
  all_goals
    simp only [w_entry,w_times,w_total,w_lit,w_add,w_mass,w_sub,sum_const,nsmul_eq_mul,
      Nat.cast_id,allowanceRows]
    omega

variable (A : Form V J) (Y : Finset V)

theorem short_header : Short (allowanceRows (Fintype.card V)) (header A Y) := by
  have h := card_le_univ Y
  have t := product_bound A.T A.T
  have fee (u v) : (excess A u v).width ≤ 1 := by
    unfold excess
    split <;> simp
  unfold header costRows
  repeat' first | with_reducible apply Short.append | with_reducible apply Short.all | with_reducible apply Short.le | intro
  all_goals
    simp only [w_entry,w_times,w_total,w_lit,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
      allowanceRows]
    first | omega | exact (Nat.add_le_add_right (fee _ _) 1).trans (by omega)

theorem short_part (i : ↥A.I) (k : ℕ) (l : List (Clause V)) :
    Short (allowanceRows (Fintype.card V)) (part A i k l) := by
  have aa := product_bound (A.Q i).A (A.Q i).A
  have ad := product_bound (A.Q i).A (A.Q i).D
  have dd := product_bound (A.Q i).D (A.Q i).D
  unfold part
  repeat' first | with_reducible apply Short.append | with_reducible apply Short.all | with_reducible apply Short.le | with_reducible apply Short.eq |
    with_reducible apply Short.moved | with_reducible apply short_encode | intro
  all_goals
    simp only [inside,w_entry,w_times,w_average,w_lit,w_add,w_mass,allowanceRows]
    omega

end Polylog.Shared.LP
