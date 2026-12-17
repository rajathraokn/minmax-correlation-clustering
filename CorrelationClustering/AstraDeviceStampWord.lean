import CorrelationClustering.AstraDeviceSpreadRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def stampWord (j : ℤ) := replyThreshold (0,j) []

theorem stamp_word (q : RadiusQuery) (v : Tape) :
    replyThreshold q v = stampWord q.2 ++ v := by
  simp [stampWord,replyThreshold,radiusSign,protect,List.append_assoc]

theorem stamp_tag (b : Bool) (v : Tape) :
    replyThreshold (radiusTag b) v = false::false::v := by
  have e : (0:ℕ).bits = [] := by simp
  change false::protect (0:ℕ).bits.reverse v = _
  rw [e]
  rfl

theorem stamp_pick_row (get : Fin n → Fin n → ℚ × ℕ) (i : Fin n) (cs : List (Fin n))
    (j : ℤ) (qs : List RadiusQuery) (v : Tape) :
    replyThresholds ((cs.map fun c => ((get c i).1,j)) ++ qs) v =
      spreadCopies cs.length (stampWord j) ++ replyThresholds qs v := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.cons_append,replyThresholds,stamp_word,ih,List.length_cons,
      spread_swap,List.append_assoc]

theorem stamp_pick (get : Fin n → Fin n → ℚ × ℕ) (cs xs : List (Fin n)) (j : ℤ)
    (qs : List RadiusQuery) (v : Tape) :
    replyThresholds (pickQueries get cs j xs qs) v =
      spreadBlock xs.length cs.length (stampWord j) (replyThresholds qs v) := by
  induction xs with
  | nil => rw [pickQueries,replyThresholds,stamp_tag]; rfl
  | cons i xs ih =>
    rw [pickQueries,replyThresholds,stamp_pick_row,replyThresholds,ih]
    simp only [spreadBlock,List.length_cons,stamp_tag,spread_swap,spreadRow,List.append_assoc]
    rfl

def stampRing (j : ℕ) := [false,false] ++ stampWord (j+1 : ℤ) ++ stampWord (j-1 : ℤ)

theorem stamp_gate (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (i : Fin n)
    (j : ℕ) (qs : List RadiusQuery) (v : Tape) :
    replyThresholds (gateQueries get i j cs qs) v =
      spreadCopies cs.length (stampRing j) ++ false::false::replyThresholds qs v := by
  induction cs with
  | nil => rw [gateQueries,replyThresholds,stamp_tag]; rfl
  | cons c cs ih =>
    rw [gateQueries,(neighbors_spec j).1,replyThresholds,replyThresholds,replyThresholds,
      ih,List.length_cons,spread_swap]
    rw [stamp_tag]
    simp only [stamp_word,stampRing,List.append_assoc]
    rfl

theorem stamp_flag (get : Fin n → Fin n → ℚ × ℕ) (cs xs : List (Fin n)) (j : ℕ)
    (v : Tape) :
    replyThresholds (flagQueries get cs j xs) v =
      spreadBlock xs.length cs.length (stampRing j) v := by
  induction xs with
  | nil => rw [flagQueries,replyThresholds,stamp_tag]; rfl
  | cons i xs ih =>
    rw [flagQueries,replyThresholds,stamp_gate,ih]
    simp only [spreadBlock,List.length_cons,stamp_tag,spread_swap,spreadRow,List.append_assoc]
    rfl

#print axioms stamp_word
#print axioms stamp_tag
#print axioms stamp_pick_row
#print axioms stamp_pick
#print axioms stamp_gate
#print axioms stamp_flag
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
