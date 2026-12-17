import CorrelationClustering.AstraGraphStream
import CorrelationClustering.AstraPacketCode

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {xs : List V} {rs : List (Row V)} {r : ℕ}

/-- Return the fixed-width packet, verifier lane width and a charge.
The weight reserves a probe allowance on every solver unit, including
the ones that require no elimination access. -/
def packedIndex (xs : List V) (r : ℕ) (rs : List (Row V)) : Packet xs r × ℕ × ℕ :=
  let h := (heightCode xs.length).run
  let block := graphStream xs r rs h.1
  let t := block.1
  let ks := keys xs r
  let z := Bits.solveReads (Bits.rowKey xs.length) (Bits.keyTest xs r)
    (Bits.rowFeeKey xs.length r) (5*r+6) (indices rs) ks t.1 (right rs) h.1
  let lane := (Bits.laneCode xs.length r).run
  let size := (Bits.packetCode xs.length r).run
  let p := Bits.directPacket xs r size.1 (Bits.packetCode_eq xs.length r) z.1
  let aux := size.2 + lane.2 + Bits.packFee ks.length (5*r+6) size.1
  (p,lane.1,(z.2+h.2+t.2+block.2+aux)*(1+Bits.probeFee ks.length (5*r+6)))

def packetExtra (xs : List V) (r : ℕ) (rs : List (Row V)) :=
  indexExtra xs r rs + streamCap xs r rs + ((Bits.packetCode xs.length r).run.2 + (Bits.laneCode xs.length r).run.2 +
    Bits.packFee (keys xs r).length (5*r+6) (bitBound xs.length r))

theorem packedIndex_spec (all : ∀ j, j ∈ xs) (sm : Small xs.length r rs) :
    let z := packedIndex xs r rs
    z.1 = (densePacket xs r rs).1 ∧ z.2.1 = laneBits xs.length r ∧
    z.2.2 ≤ ((densePacket xs r rs).2 + packetExtra xs r rs) *
      (1+Bits.probeFee (keys xs r).length (5*r+6)) := by
  obtain ⟨eq,le⟩ := indexPacket_spec all sm
  obtain ⟨same,cap⟩ := graphReads all sm
  simp only [packedIndex,graphStream_eq,Bits.directPacket_eq,Bits.laneCode_eq,Bits.packetCode_eq,packetExtra]
  refine ⟨same.trans eq,trivial,Nat.mul_le_mul_right _ ?_⟩
  rw [← add_assoc (densePacket xs r rs).2]
  rw [← add_assoc (densePacket xs r rs).2]
  exact Nat.add_le_add_right (Nat.add_le_add (cap.trans le) (graphStream_cost sm)) _

theorem packetExtra_le (xs : List V) (pos neg : V → Finset V) (r B : ℕ) :
    packetExtra xs r (rows xs pos neg B r) ≤ (xs.length+524288)^(2232*r+11160) := by
  let N := xs.length+524288
  let H := N^(24*r+120)
  have cap := dimensions xs pos neg r B
  have big : 4096 ≤ H := cap.big
  have two : 2 ≤ H := by omega
  have twoN : 2 ≤ N := by unfold N; omega
  have depth : r ≤ H := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left twoN r).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨row,key⟩ := Bits.key_fees big cap.nodes depth
  have idx := Bits.indexFee_power big cap.count cap.size row key cap.coeff cap.lim
  obtain ⟨p,q⟩ := Bits.packetCode_cost big cap.nodes depth
  have bits : bitBound xs.length r ≤ H := (bits_power _ _).trans
    (Nat.pow_le_pow_right (by omega : 0 < N) (by omega))
  have pack := Bits.packFee_power big cap.size key bits
  have out := Rate.plus two (Rate.plus two idx (streamCap_le cap depth)) (Rate.plus two (Rate.plus two p q) pack)
  change packetExtra xs r (rows xs pos neg B r) ≤ H^93 at out
  unfold H at out
  rw [← pow_mul,show (24*r+120)*93 = 2232*r+11160 by ring] at out
  exact out

def packetWork (xs : List V) (pos neg : V → Finset V) (r : ℕ) :=
  ∑ B ∈ Finset.range (xs.length+1), (packedIndex xs r (rows xs pos neg B r)).2.2

theorem packetWork_le (all : ∀ j, j ∈ xs) (nd : xs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    packetWork xs pos neg r ≤ (xs.length+524288)^(4444*r+22217) := by
  let N := xs.length+524288
  have two : 2 ≤ N := by unfold N; omega
  have per (B : ℕ) (h : B ∈ Finset.range (xs.length+1)) :
      (packedIndex xs r (rows xs pos neg B r)).2.2 ≤
        ((densePacket xs r (rows xs pos neg B r)).2 + N^(2232*r+11160)) *
          (1+Bits.probeFee (keys xs r).length (5*r+6)) := by
    have sm := rows_small all nd pos neg B r (Nat.le_of_lt_succ (Finset.mem_range.mp h))
    exact (packedIndex_spec all sm).2.2.trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (packetExtra_le _ _ _ _ _) _))
  refine le_trans (Finset.sum_le_sum per) ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
  have z := le_refl (N^(2232*r+11160))
  have extra := Rate.times (Rate.small (show xs.length+1 ≤ N by unfold N; omega)) z
  have old := dense_all all nd pos neg r
  unfold denseWork at old
  have d := (Nat.le_add_right _ _).trans old
  have u := Rate.plus two (by simp : 1 ≤ N^0) (probe_power xs r)
  exact (Rate.times (Rate.plus two d extra) u).trans
    (Nat.pow_le_pow_right (by omega : 0 < N) (by omega))

#print axioms packedIndex_spec
#print axioms packetExtra_le
#print axioms packetWork_le
end CorrelationClustering.Astra.Exec
