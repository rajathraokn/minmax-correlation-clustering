import Mathlib.Data.Nat.Size
import CorrelationClustering.AstraBoxWire

namespace CorrelationClustering.Astra.UnitBox

abbrev ScoreRow := ℕ × ℕ × ℕ

def scorePack (s : ScoreRow) := wirePair s.1.bits (wirePair s.2.1.bits s.2.2.bits)

def scoreWidth (s : ScoreRow) := max s.1.size (max s.2.1.size s.2.2.size)

theorem score_size (s : ScoreRow) :
    (scorePack s).length = 2*s.1.size + 2*s.2.1.size + s.2.2.size + 2 := by
  have pair (x y : List Bool) : (wirePair x y).length = 2*x.length+1+y.length := by
    induction x with
    | nil => simp [wirePair,Nat.add_comm]
    | cons b x ih =>
      change (true::b::wirePair x y).length = _
      rw [List.length_cons,List.length_cons,List.length_cons,ih]
      omega
  rw [scorePack,pair,pair,Nat.size_eq_bits_len,Nat.size_eq_bits_len,Nat.size_eq_bits_len]
  omega

theorem score_mul (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl)

theorem score_add (a b : ℕ) : (a+b).size ≤ max a.size b.size+1 := by
  have x : a < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_left _ _)
  have y : b < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_right _ _)
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

def scoreStep (s q : ScoreRow) : ScoreRow :=
  ((q.1*s.2.2+s.1)*q.2.2,q.2.1*s.2.2+s.2.1*q.2.2,s.2.2*q.2.2)

theorem score_step (s q : ScoreRow) :
    scoreWidth (scoreStep s q) ≤ scoreWidth s + (scorePack q).length := by
  have a := score_mul q.1 s.2.2
  have b := score_add (q.1*s.2.2) s.1
  have c := score_mul (q.1*s.2.2+s.1) q.2.2
  have d := score_mul q.2.1 s.2.2
  have e := score_mul s.2.1 q.2.2
  have f := score_add (q.2.1*s.2.2) (s.2.1*q.2.2)
  have g := score_mul s.2.2 q.2.2
  simp only [scoreWidth,scoreStep,score_size]
  omega

def scoreSeed : ScoreRow := (0,0,1)

def scoreFold (qs : List ScoreRow) := qs.foldl scoreStep scoreSeed

theorem score_fold (qs : List ScoreRow) (s : ScoreRow) :
    scoreWidth (qs.foldl scoreStep s) ≤ scoreWidth s + (qs.map (fun q => (scorePack q).length)).sum := by
  induction qs generalizing s with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldl_cons,List.map_cons,List.sum_cons,← add_assoc]
    exact (ih _).trans (Nat.add_le_add_right (score_step s q) _)

/-- Every intermediate accumulator fits a linear function of the bit input. -/
theorem score_prefix (qs : List ScoreRow) (i : ℕ) :
    (scorePack (scoreFold (qs.take i))).length ≤
      5*(qs.map (fun q => (scorePack q).length)).sum+7 := by
  let f := fun q => (scorePack q).length
  have le : ((qs.take i).map f).sum ≤ (qs.map f).sum := by
    have e := congrArg (fun xs => (xs.map f).sum) (List.take_append_drop i qs)
    simp only [List.map_append,List.sum_append] at e
    exact (Nat.le_add_right _ _).trans_eq e
  have h := (score_fold (qs.take i) scoreSeed).trans (Nat.add_le_add_left le _)
  have one : scoreWidth scoreSeed = 1 := by simp [scoreWidth,scoreSeed,← Nat.size_eq_bits_len]
  rw [one] at h
  change scoreWidth (scoreFold (qs.take i)) ≤ 1+(qs.map f).sum at h
  rw [score_size]
  unfold scoreWidth at h
  unfold f at h
  omega

#print axioms score_size
#print axioms score_mul
#print axioms score_add
#print axioms score_step
#print axioms score_fold
#print axioms score_prefix
end CorrelationClustering.Astra.UnitBox
