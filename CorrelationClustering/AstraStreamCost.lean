import CorrelationClustering.AstraJointPivot

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ : Type*} [DecidableEq κ] {ks : List κ}
  {cmp : κ → κ → Bool × ℕ} {k : ℕ}

theorem streamFee (w : ℕ) : 3*(4*w+7)+4 ≤ fee w := by
  have grow : 3*w+1 ≤ (3*w+1)^3 := Nat.le_self_pow (by decide) _
  unfold fee scalarFee
  omega

omit [DecidableEq κ] in
theorem shuttle_cost (ks : List κ) (A : Elim.Mat κ) {w : ℕ} (h : ∀ i j, Width w (A i j)) :
    (shuttle ks (rowsOf ks (encodeMat A))).2 ≤ ks.length^2*fee w := by
  have bound := Nat.mul_le_mul_left (ks.length^2) (streamFee w)
  rw [mul_add,← mul_assoc,mul_comm (ks.length^2) 3,mul_assoc] at bound
  have cells := grid_length ks A h
  have rows : ks.length ≤ ks.length^2 := by nlinarith
  simp only [shuttle]
  omega

theorem streamRun_cost (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k) (w : ℕ) (is : List κ)
    (A : Elim.Mat κ) (h : Elim.During ks w is A) :
    let z := streamRun ks cmp w is (rowsOf ks (encodeMat A))
    z.2 ≤ (z.1.2 + ks.length^2)*fee w := by
  induction is generalizing A with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    have small := (first_width h).2
    have pay := shuttle_cost ks A small
    have hit := (probeScan_spec all ok (encodeMat A) w i ks).1
    have tests : (fun j => nonzero w (encodeMat A j i)) =
        (fun j => decide (A j i ≠ 0)) := funext fun j => nonzero_spec (small j i)
    rw [tests] at hit
    dsimp only
    rw [streamRun,shuttle_eq,hit]
    cases chosen : ks.find? (fun j => decide (A j i ≠ 0)) with
    | none => exact pay.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    | some j =>
      have nz : A j i ≠ 0 := by simpa using List.find?_some chosen
      let B := Elim.exchange A i j
      have pivot : B i i ≠ 0 := by simpa [B,Elim.exchange] using nz
      have bound (u v) : Width w (B u v) := small _ _
      rw [Elim.During] at h
      have path := h.2 j chosen
      rw [Elim.table_eq all] at path
      have cells : (fun u v => (cellProbe cmp w (rowsOf ks (encodeMat A)) i j u v).1) =
          encodeMat (Elim.sweep B i) := by
        funext u v
        exact (cellProbe_spec all ok (encodeMat A) w i j u v).1.trans
          (pivotCell_spec w B i u v bound pivot).1
      have next := ih (Elim.sweep B i) path
      simp only [cells]
      refine (Nat.add_le_add pay next).trans ?_
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)

#print axioms shuttle_cost
#print axioms streamRun_cost
end CorrelationClustering.Astra.Exec.Bits
