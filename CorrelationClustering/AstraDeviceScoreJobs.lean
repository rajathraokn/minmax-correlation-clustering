import CorrelationClustering.AstraBoxScore
import CorrelationClustering.AstraDeviceDepthJudge

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def scoreFields (q : Ratio.Term) : UnitBox.ScoreRow :=
  (q.1,Ratio.num q,Ratio.den q)

theorem score_form (xs : List Ratio.Term) :
    UnitBox.scoreFold (xs.reverse.map scoreFields) =
      ((Ratio.form xs).1.val,(Ratio.form xs).2.1.val,(Ratio.form xs).2.2.val) := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    unfold UnitBox.scoreFold at *
    rw [List.reverse_cons,List.map_append,List.foldl_append,ih]
    rfl

def scoreOperands (qs : List UnitBox.ScoreRow) : JudgePair :=
  let s := UnitBox.scoreFold qs
  (s.1,s.2.1)

theorem score_operands (xs : List Ratio.Term) :
    scoreOperands (xs.reverse.map scoreFields) = judgeTerms xs := by
  rw [scoreOperands,score_form]
  rfl

def scoreJobs (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :=
  let xs := List.finRange n
  let T := (enumerate xs S).toFinset
  (ticks m).map fun j => (scoreTerms xs get T u k m j).reverse.map scoreFields

theorem score_jobs (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    (scoreJobs get S m u k).map scoreOperands = gridPairs get S m u k := by
  simp only [scoreJobs,gridPairs,List.map_map,Function.comp_def,score_operands]

#print axioms score_form
#print axioms score_operands
#print axioms score_jobs
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
