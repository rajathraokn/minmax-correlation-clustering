import Polylog.Instance

/-! Row budgets. Use a single polynomial upper bound for both
types of clauses, independent of all intermediate domains. -/
namespace Polylog.Shared.LP
open Finset
variable {V I J : Type}

theorem flat_bound {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h a)

theorem flat_size {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,h,ih,add_comm]

@[simp] theorem le_size (a b : Aff V) : (leRow a b).length = 1 := rfl
@[simp] theorem eq_size (a b : Aff V) : (eqRow a b).length = 2 := rfl

theorem Model.build_size [DecidableEq I] (D : Model V I) (m : ℕ) :
    (D.build m).length = D.rows.length + D.order.length*(m+1) := by
  rw [build,List.length_append,move,List.length_map]
  congr 1
  apply flat_size
  intro i
  rw [flat_size _ (D.tangent m i) 1 (fun _ => rfl),List.length_range,mul_one]

variable [LinearOrder V]

theorem each_size (S : Finset V) (g : V → Rows V) :
    (each S g).length = ∑ a ∈ S, (g a).length := by
  rw [each,List.length_flatMap,← List.sum_toFinset _ (S.sort_nodup (· ≤ ·)),sort_toFinset]

variable [Fintype V] (G : Graph V) (B : ℚ)

theorem base_size (i : ℕ) (Y : Finset V) :
    (base G B i Y).length =
      1+2*Fintype.card V^2+2*Y.card+2*Y.card^2+Y.card^3+Y.card := by
  simp only [base,List.length_append,each_size,eq_size,le_size,sum_const,
    card_univ,nsmul_eq_mul,Nat.cast_id]
  ring

theorem edge_size (i j : ℕ) (q : Query V) :
    (edge i j q).length = 5+Fintype.card V^2 := by
  simp only [edge,List.length_append,each_size,le_size,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  ring

def unitRows (n : ℕ) := 6+4*n^2+3*n+n^3

theorem emit_bound (a : Clause V) :
    (emit G B a).length ≤ unitRows (Fintype.card V) := by
  cases a with
  | base i Y =>
    rw [emit,base_size,unitRows]
    have h := card_le_univ Y
    have hh := Nat.pow_le_pow_left h 2
    have hhh := Nat.pow_le_pow_left h 3
    omega
  | edge i j q =>
    rw [emit,edge_size,unitRows]
    omega

theorem net_bound (T : Net V) (Y : Finset V) :
    (encode G B (T.emit Y 0 1)).length ≤ (2*T.size+1)*unitRows (Fintype.card V) := by
  rw [← Net.length Y T 0 1]
  exact flat_bound _ _ _ (emit_bound G B)

theorem root_bound [DecidableRel G.hard] :
    (root G B).length ≤ 2+Fintype.card V+2*Fintype.card V^2 := by
  simp only [root,List.length_append,each_size,eq_size,le_size,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  have h := card_le_univ G.verts
  apply Nat.add_le_add (Nat.add_le_add le_rfl h)
  calc
    _ ≤ ∑ _u ∈ G.verts, Fintype.card V*2 :=
      sum_le_sum fun u _ => Nat.mul_le_mul_right _ (card_le_univ _)
    _ = G.verts.card * (Fintype.card V*2) := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ Fintype.card V * (Fintype.card V*2) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

end Polylog.Shared.LP
