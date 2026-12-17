import CorrelationClustering.AstraRatioEval

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {xs : List V}

def ratioRoot (xs : List V) (B r : ℕ) (w : Col V → ℚ) :=
  let p := Bits.startWord xs.length r
  let z := ratioEval xs B p.1.1 r xs.toFinset 1 p.1.2 (fun c => (w c,1))
  (z.1,z.2+p.2)

theorem ratioRoot_spec (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (B r : ℕ) (w : Col V → ℚ)
    (hn : 0 < xs.length) (hb : B ≤ xs.length) :
    let a := ratioRoot xs B r w
    a.1 = (scaleScan xs B r w).1 ∧ a.2 ≤ scaleCap xs.length r + scaleCap xs.length r := by
  obtain ⟨eq,cost⟩ := Bits.startWord_spec xs.length r
  have a := root_eval all nd B r w _ _ (ratioPrice_bound all nd r B w hn hb)
  have b := root_eval all nd B r w _ _ (scalePrice_bound _ _ _ w hn hb)
  simp only [ratioRoot,scaleScan,eq,ratioEval_eq all nd,evalScale_eq]
  refine ⟨a.1.trans b.1.symm,(Nat.add_le_add a.2 cost).trans ?_⟩
  unfold scaleCap
  rw [Nat.mul_add _ _ (thresholdCap _ _)]
  have l := Nat.mul_le_mul_left ((xs.length+2)^r) (show thresholdCap xs.length r ≤
      perNode xs.length r + thresholdCap xs.length r + thresholdCap xs.length r from
      Nat.le_add_left _ _)
  omega

#print axioms ratioRoot_spec
end CorrelationClustering.Astra.Exec
