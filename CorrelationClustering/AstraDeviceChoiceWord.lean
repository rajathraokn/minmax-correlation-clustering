import CorrelationClustering.AstraDeviceRepackRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem choice_distance (read : Query (Fin n)) (x y : Fin n) :
    (stretchRows (denseRows read))[squareIndex n y.val x.val]?.getD 0 =
      ((meterMatrix (List.finRange n) read).1 y x).1 := by
  have h := distance_read 0 (densePoint read) (fun c => (read c).2) x y
  rw [offset_index,dense_rows] at h
  rw [← dense_meter read]
  exact h

def localTick (k K Z : ℕ) (bs : Tape) (xs : List ℚ) :=
  winningTick (scoredRows k (4*Z/K) (128*Z) bs.length (flagPoints bs) xs)

theorem choice_score (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let ys := stretchRows (denseRows read)
    localTick k K Z (packedMask S) ys = chosenTick get S m u k ∧
      orderedIds k K Z (packedMask S) ys = (gridCenters get S m u k).map Fin.val := by
  intro get m u ys
  have eq : meterMatrix (List.finRange n) (slotQuery 0 (densePoint read) (fun c => (read c).2)) =
      meterMatrix (List.finRange n) read := dense_meter read
  have h := win_scores 0 (densePoint read) (fun c => (read c).2) S m u k
  have g := win_flags 0 (densePoint read) (fun c => (read c).2) S k K Z
  simp only [eq,dense_rows] at h g
  refine ⟨?_,g⟩
  have len : (packedMask S).length = n := by simp [packedMask]
  rw [localTick,len,flag_points,← (count_spec K Z).1,← show (scaleWord k Z).1.1 = 128*Z by
    rw [scaleWord_eq]]
  exact (congrArg winningTick h).trans (win_tick get S m u k)

def localChoice (n x : ℕ) (q : ℚ) (xs : List ℚ) (cs : List ℕ) :=
  cs.find? fun y => decide (xs[squareIndex n y x]?.getD 0 ≤ q)

theorem choice_first (read : Query (Fin n)) (x : Fin n) (j u : ℕ) (cs : List (Fin n)) :
    let get := (meterMatrix (List.finRange n) read).1
    localChoice n x.val ((j : ℚ)/u) (stretchRows (denseRows read)) (cs.map Fin.val) =
      (meterFirst (probeAt get j u x) cs).1.map Fin.val := by
  intro get
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,localChoice,List.find?_cons,choice_distance,meterFirst]
    simp only [probeAt,test_eq,Int.cast_natCast,get,localChoice] at *
    cases h : decide (((meterMatrix (List.finRange n) read).1 c x).1 ≤ (j : ℚ)/u) <;>
      simp only [h, Bool.false_eq_true,if_false,if_true] <;> first | rfl | exact ih

def choiceWord (n : ℕ) (c : Option ℕ) :=
  match c with
  | none => List.replicate (n+1).bits.length false
  | some i => (paddedId n i).reverse

theorem choice_word (c : Option (Fin n)) :
    choiceWord n (c.map Fin.val) = (wordBits c).reverse := by
  cases c with
  | some i => simp only [Option.map_some,choiceWord,bridge_id]
  | none =>
    have zero (w : ℕ) : Bits.field w 0 = List.replicate w false := by
      induction w with
      | zero => rfl
      | succ w ih => simp [Bits.field,ih,List.replicate_succ]
    simp [choiceWord,wordBits,labelCode,labelWidth,zero,Nat.size_eq_bits_len]

#print axioms choice_distance
#print axioms choice_score
#print axioms choice_first
#print axioms choice_word
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
