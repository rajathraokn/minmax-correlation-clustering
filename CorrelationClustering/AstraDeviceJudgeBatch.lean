import CorrelationClustering.AstraDeviceJudgeRead

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def judgeFirst : List JudgePair → Tape → Tape
  | [],a => a
  | q::qs,a => judgeFirst qs (true::protect q.1.bits a)

def judgeSecond : List JudgePair → Tape → Tape
  | [],t => t
  | q::qs,t => judgeSecond qs (protect q.2.bits t)

theorem judge_many (qs : List JudgePair) (a t z v : Tape) :
    drive judgeTable (qs.map judgeFee).sum (.next,judgeFirst qs a,judgeSecond qs t,z,v) =
      some (.next,a,t,z,tagged (qs.map judgeBool) ++ v) := by
  induction qs generalizing a t with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,add_comm,judgeFirst,judgeSecond,drive_join _ (ih _ _)]
    exact judge_one q a t z _

def judgeWork (qs : List JudgePair) := (qs.map judgeFee).sum+1+1

theorem judge_batch (qs : List JudgePair) (a t z v : Tape) :
    Stops judgeTable (.start,judgeFirst qs (false::a),judgeSecond qs t,z,v)
      (.done,a,t,z,protect (qs.map judgeBool) v) (judgeWork qs) := by
  rw [tagged_protect]
  have h := judge_many qs (false::a) t z (false::v)
  exact ⟨(drive_join _ h 1).trans rfl,rfl⟩

def judgeTerms (xs : List Ratio.Term) : JudgePair :=
  let f := Ratio.form xs
  (f.1.val,f.2.1.val)

theorem judge_check (xs : List Ratio.Term) :
    judgeBool (judgeTerms xs) = (Ratio.check xs).1 := by
  rw [Ratio.check_eq]
  obtain ⟨pos,eq⟩ := Ratio.form_spec xs
  unfold judgeBool judgeTerms
  dsimp only
  apply decide_eq_decide.mpr
  rw [eq,div_le_iff₀ (by positivity),zero_mul,sub_nonpos]
  norm_cast

#print axioms judge_many
#print axioms judge_batch
#print axioms judge_check
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
