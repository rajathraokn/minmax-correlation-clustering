import CorrelationClustering.AstraMixExecute

namespace CorrelationClustering.Astra.Exec.Mix
open LP
variable {V : Type*} [DecidableEq V] {xs : List V}

def finish (xs : List V) (B r : ℕ) (read : Query V) :=
  let p := Bits.startWord xs.length r
  let z := execute xs B p.1.1 r xs.toFinset 1 p.1.2 read
  (z.1,z.2+p.2)

theorem finish_spec (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (B r : ℕ) (w : Col V → ℚ)
    (hn : 0 < xs.length) (hb : B ≤ xs.length) (safe : PathSafe xs.length r w)
    (read : Query V) (val : values read = w) (cost : Budget read r (allowance xs.length r 0)) :
    let a := finish xs B r read
    let C := scaleCap xs.length r
    a.1 = (scaleScan xs B r w).1 ∧ a.2 ≤ (C+C)+(C+C) := by
  obtain ⟨eq,start⟩ := Bits.startWord_spec xs.length r
  obtain ⟨same,fee⟩ := runAt_spec all nd B r w _ _ (radialPrice_bound all nd r B w hn hb safe)
    safe r 0 xs.toFinset 1 ((rootA xs.length r)^2) w read val cost (zero_add _) le_rfl .start .start
  have b := root_eval all nd B r w _ _ (scalePrice_bound _ _ _ w hn hb)
  simp only [finish,scaleScan,eq,execute_eq all nd,evalScale_eq,Nat.cast_one,div_one]
  refine ⟨same.trans b.1.symm,(Nat.add_le_add ((Nat.le_add_right _ _).trans fee) start).trans ?_⟩
  unfold scaleCap
  simp only [Nat.mul_add _ _ (thresholdCap _ _)]
  omega

#print axioms finish_spec
end CorrelationClustering.Astra.Exec.Mix
