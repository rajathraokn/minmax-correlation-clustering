import CorrelationClustering.AstraDeviceMaskPair
import CorrelationClustering.AstraDeviceTwin

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

abbrev MakePC := Sum MaskPC (Sum TwinPC TwinPC)
def middlePair := seqTable (twin false) (twin true) (fun _ => TwinPC.start)
def makePair : Table MakePC :=
  seqTable maskPair middlePair (fun _ => Sum.inl TwinPC.start)

def pairCost (n t w : ℕ) := 8*n + 7*t + 7*w + 14

/-- All four stacks start unframed. Only one copy of each datum is needed.
The first mask length supplies the two unary counters. -/
theorem make_pair (p t x u : Tape) :
    let a := unary p.length
    Stops makePair (.inl .start,p,t,x,u)
      (.inr (.inr .done),protect a a,protect t t,protect x x,protect p u)
      (pairCost p.length t.length x.length) := by
  intro a
  have b := mask_pair p t x u
  have f := twin_run false (protect a a) t x (protect p u)
  have g := twin_run true (protect a a) x (protect t t) (protect p u)
  have h := seq_stops (q := twin true) (fun _ => TwinPC.start) f g
  rw [show pairCost p.length t.length x.length =
    8*p.length+4+1+(7*t.length+4+1+(7*x.length+4)) by unfold pairCost; omega]
  exact seq_stops (q := middlePair) (fun _ => Sum.inl TwinPC.start) b h

#print axioms make_pair
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def plainInput (c : Fin n) (t : Tape) (P U : Finset (Fin n)) : Config MakePC :=
  (.inl .start,packedMask P,t,wordBits (some c),packedMask U)

theorem plain_input (c : Fin n) (t : Tape) (P U : Finset (Fin n)) :
    Stops makePair (plainInput c t P U) (.inr (.inr .done),(entryStart c t P U).2)
      (pairCost n t.length (labelWidth n)) := by
  have h := make_pair (packedMask P) t (wordBits (some c)) (packedMask U)
  have len : (packedMask P).length = n := by simp [packedMask]
  have w : (wordBits (some c)).length = labelWidth n := field_length _ _
  dsimp only at h
  rw [len,w] at h
  exact h

#print axioms plain_input
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem pair_cap (n w : ℕ) (hw : w ≤ n+1) :
    pairCost n (n*(2*w+1)+1+w) w + 1 ≤ 16*(n+2)^2 := by
  unfold pairCost
  nlinarith [Nat.mul_le_mul_left n hw,Nat.zero_le (n^2)]

#print axioms pair_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def plainClass := seqTable makePair branchClass (fun _ => Sum.inl (Guard.start (Sum.inl LoadPC.start)))

theorem plain_run (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) {k : ℕ}
    (h : EntryTrace U p c k) :
    let t := rowInput id none p.1.val.rows []
    ∃ i ≤ 16*(n+2)^2 + k, ∃ d,
      Stops plainClass (liftCfg Sum.inl (plainInput c t p.2 U)) (liftCfg Sum.inr d) i ∧
      ∀ tab : RetainTable n, ((wireLabel p.1.val id c).1,childFromRun tab c d) =
        (retainEntry (List.finRange n) U p tab c).1 := by
  intro t
  obtain ⟨d,hd,eq⟩ := h
  have gen := plain_input c t p.2 U
  have run := seq_stops (q := branchClass)
    (fun _ => Sum.inl (Guard.start (Sum.inl LoadPC.start))) gen hd
  refine ⟨_,?_,d,run,eq⟩
  have len : p.1.val.rows.length = n := p.1.property.trans List.length_finRange
  simp only [t,rowInput,List.length_append,wire_length,len,wireSize,List.length_nil,
    Nat.add_zero,wordBits,field_length]
  exact Nat.add_le_add_right (pair_cap n _ (Nat.size_le.mpr Nat.lt_two_pow_self)) k

#print axioms plain_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
