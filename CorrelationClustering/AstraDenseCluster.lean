import CorrelationClustering.AstraDenseCode

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

def densePacket (xs : List V) (r : ℕ) (rs : List (Row V)) : Packet xs r × ℕ :=
  let ks := keys xs r
  let is := indices rs
  let h := (heightCode xs.length).run
  let grid := Bits.fillDense xs r rs h.1
  let b := right rs
  let z := Bits.liveMeter (Bits.keyTest xs r) ks grid.1 b h.1 is
  let out := Bits.liveRecover (Bits.keyTest xs r) ks is h.1 (mask grid.1 z.1) (rhs b z.1)
  (packPoint xs r out.1,z.2+out.2+h.2+grid.2)

theorem densePacket_eq (xs : List V) (r : ℕ) (rs : List (Row V)) (sm : Small xs.length r rs) :
    densePacket xs r rs = ((livePacket xs r rs).1,(livePacket xs r rs).2 +
      (Bits.fillDense xs r rs (height xs.length)).2) := by
  have ht : (heightCode xs.length).run.1 = height xs.length := Bits.Code.run_val _
  simp only [densePacket,livePacket,ht,(Bits.fillDense_spec r rs sm).1]

open Rate in
theorem fill_cost (xs : List V) (pos neg : V → Finset V) (r B : ℕ)
    (sm : Small xs.length r (rows xs pos neg B r)) :
    (Bits.fillDense xs r (rows xs pos neg B r) (height xs.length)).2 ≤
      (xs.length+524288)^(288*r+1440) := by
  let N := xs.length+524288
  let H := N^(24*r+120)
  have cap := dimensions xs pos neg r B
  have big : 4096 ≤ H := cap.big
  have two : 2 ≤ H := by omega
  have twoN : 2 ≤ N := by unfold N; omega
  have depth : r ≤ H := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left twoN r).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have rowsLe := cap.count
  rw [indices_size] at rowsLe
  have c (x : ℕ) (h : x ≤ 4096) : x ≤ H^1 := small (h.trans big)
  have one : 1 ≤ H^0 := by simp
  have hist := plus two (times (c 5 (by decide)) (small depth)) (c 6 (by decide))
  have fee := plus two hist (plus two (plus two (small cap.coeff) (small cap.coeff)) one)
  have terms := times (plus two (small cap.nodes) (c 3 (by decide))) fee
  have out := times (small rowsLe) (times (small cap.size) terms)
  have high : H^12 = N^(288*r+1440) := by
    unfold H
    rw [← pow_mul,show (24*r+120)*12 = 288*r+1440 by ring]
  rw [show xs.length+524288 = N by rfl,← high]
  exact (Bits.fillDense_spec r _ sm).2.trans
    (out.trans (Nat.pow_le_pow_right (by omega : 0 < H) (by decide)))

def denseRoutine (xs : List V) (r : ℕ) : Routine xs r :=
  fun rs => (densePacket xs r rs).1

def denseCluster {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : Fin n → Fin n :=
  (checked (denseRoutine (List.finRange n) r) G.pos G.neg).1

theorem denseCluster_eq {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    denseCluster G r = cluster G r := by
  have all : ∀ j : Fin n, j ∈ List.finRange n := by simp
  have h (B : ℕ) (hb : B ≤ (List.finRange n).length) :
      denseRoutine (List.finRange n) r (rows (List.finRange n) G.pos G.neg B r) =
      liveRoutine (List.finRange n) r (rows (List.finRange n) G.pos G.neg B r) := by
    have sm := rows_small all (List.nodup_finRange n) G.pos G.neg B r hb
    simp only [denseRoutine,liveRoutine,densePacket_eq _ _ _ sm]
  rw [← liveCluster_eq,denseCluster,liveCluster,checked_congr _ _ _ _ h]

def denseWork (xs : List V) (pos neg : V → Finset V) (r : ℕ) :=
  (∑ B ∈ Finset.range (xs.length+1), (densePacket xs r (rows xs pos neg B r)).2) +
    (∑ b ∈ Finset.range (xs.length+1), pivotCost xs r (rows xs pos neg b r)) *
      Bits.probeFee (keys xs r).length (5*r+6)

theorem dense_all (all : ∀ j, j ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    denseWork vs pos neg r ≤ (vs.length+524288)^(4440*r+22204) := by
  have per (B : ℕ) (h : B ∈ Finset.range (vs.length+1)) :
      (densePacket vs r (rows vs pos neg B r)).2 ≤
        (livePacket vs r (rows vs pos neg B r)).2 + (vs.length+524288)^(288*r+1440) := by
    have sm := rows_small all nd pos neg B r (Nat.le_of_lt_succ (Finset.mem_range.mp h))
    rw [densePacket_eq _ _ _ sm]
    exact Nat.add_le_add_left (fill_cost vs pos neg r B sm) _
  refine (Nat.add_le_add_right (Finset.sum_le_sum per) _).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,add_right_comm]
  have z := le_refl ((vs.length+524288)^(288*r+1440))
  have fee := Rate.times (Rate.small (show vs.length+1 ≤ vs.length+524288 by omega)) z
  exact (Rate.plus (by omega : 2 ≤ vs.length+524288) (joint_all all nd pos neg r) fee).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem dense_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    (G.maxCost (denseCluster G r) : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → denseWork (List.finRange n) G.pos G.neg r ≤ n^(799280*⌈1/ε⌉₊)) := by
  intro r
  constructor
  · rw [denseCluster_eq]; exact deterministic_fin G ε he q
  intro hn
  have h := dense_all (by simp : ∀ j : Fin n, j ∈ List.finRange n)
    (List.nodup_finRange n) G.pos G.neg r
  rw [List.length_finRange] at h
  exact h.trans (remove_offset hn ε he 4440 22204)

#print axioms densePacket_eq
#print axioms fill_cost
#print axioms denseCluster_eq
#print axioms dense_all
#print axioms dense_fin
end CorrelationClustering.Astra.Exec
