import CorrelationClustering.AstraBoxPolicy

namespace CorrelationClustering.Astra.UnitBox

def opalHeight (q : Question) :=
  2 + ∑ i, ((q.rhs i).natAbs + ∑ j, (q.coeff i j).natAbs)

theorem opal_height (p : Policy) (h : List Bool) :
    opalHeight (propose p h) = opalHeight p.base := by
  have e (i : Fin p.base.rows) : (factor (p.slots i) (true::h).reverse).natAbs = 1 := by
    unfold factor
    split <;> rfl
  simp only [opalHeight,propose,Matrix.of_apply,Int.natAbs_mul,e,one_mul]

theorem opal_bound (q : Question) (L : ℕ) (h : Small q L) :
    opalHeight q ≤ 2 + q.rows * ((q.cols+1)*2^L) := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin q.rows, (2^L + ∑ _j : Fin q.cols, 2^L) :=
      Finset.sum_le_sum fun i _ =>
        Nat.add_le_add (h.2 i) (Finset.sum_le_sum fun j _ => h.1 i j)
    _ = _ := by simp [Nat.succ_mul,Nat.add_comm]

theorem opal_scale (p : Policy) (h : List Bool) (L : ℕ) (b : Small p.base L) :
    opalHeight (propose p h) ≤ 2 + p.base.rows * ((p.base.cols+1)*2^L) := by
  rw [opal_height]
  exact opal_bound p.base L b

def opalScan (ask : ℕ → Question → Bool) (p : Policy) : ℕ → List Bool → List Bool
  | 0, h => h
  | k+1, h => opalScan ask p k (ask (opalHeight p.base) (propose p h)::h)

theorem opal_scan (ask : ℕ → Question → Bool)
    (ok : ∀ q, ask (opalHeight q) q = answer q)
    (p : Policy) (k : ℕ) (h : List Bool) :
    opalScan ask p k h = decisions p k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih => rw [opalScan,← opal_height p h,ok,ih,decisions]

end CorrelationClustering.Astra.UnitBox
