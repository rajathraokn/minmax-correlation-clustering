import CorrelationClustering.AstraDeviceStageBlocks

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def stagePassTime (ps : List (GridPass n)) :=
  stageCost (wordBits (n := n) none) (passRaw ps)

def stageInput (ps : List (GridPass n)) (U : Finset (Fin n)) (t v : Tape) : Four Tape :=
  (protect (passRaw ps).reverse [],false::protect (packedMask U).reverse (false::t),
    wordBits (n := n) none,v)

theorem stage_pass (ps : List (GridPass n)) (U : Finset (Fin n)) (t v : Tape) :
    Stops stageBlocks (.inl .wfst,stageInput ps U t v)
      (.inr .halt,passSourceInput ps U t (wordBits (n := n) none) v) (stagePassTime ps) := by
  have e : passTail n = false::wordBits (n := n) none := by
    simp [passTail,rowInput,framed]
  unfold passSourceInput
  rw [e]
  exact stage_blocks (passRaw ps) _ _ _

#print axioms stage_pass
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem stage_charge (hn : 0 < n) (ps : List (GridPass n)) (K : ℕ)
    (cap : K = passBudget n * ps.length) (pos : passBudget n ≤ K) :
    stagePassTime ps+1 ≤ 6*K := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have e : 4*labelWidth n+14 ≤ passBudget n := by
    nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have l := (pass_writer_charge hn ps K cap pos).1
  unfold stagePassTime stageCost passRaw wordBits
  rw [field_length]
  omega

#print axioms stage_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
