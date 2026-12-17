import CorrelationClustering.AstraGramWords
import CorrelationClustering.AstraWordCluster

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

def scalarPacket (xs : List V) (r : ℕ) (rs : List (Row V)) : Packet xs r × ℕ :=
  let ks := keys xs r
  let is := indices rs
  let A := dense xs r rs
  let b := right rs
  let M := height xs.length
  let z := Bits.meter (Bits.wordQuestion ks A b M is) is ∅
  let out := Bits.gramRecover ks is M (mask A z.1) (rhs b z.1)
  (packPoint xs r out.1,z.2+out.2)

def scalarRoutine (xs : List V) (r : ℕ) : Routine xs r :=
  fun rs => (scalarPacket xs r rs).1

theorem scalarPacket_eq (xs : List V) (r : ℕ) (rs : List (Row V))
    (sm : Small xs.length r rs) :
    scalarPacket xs r rs = ((wordPacket xs r rs).1,(wordPacket xs r rs).2 +
      Bits.gramFee (Fintype.card (Ids rs)) (keys xs r).length (height xs.length)) := by
  have small (s : Finset (Ids rs)) (l j) : |mask (dense xs r rs) s l j| ≤ height xs.length := by
    simp only [mask,Matrix.of_apply]
    split
    · exact dense_bound xs rs sm l j
    · simp
  have bound (s : Finset (Ids rs)) (l) : |rhs (right rs) s l| ≤ height xs.length := by
    rw [rhs]
    split
    · have h := (sm l.1 (List.mem_toFinset.mp l.2)).2.1
      rw [← Int.natCast_natAbs]
      exact_mod_cast h.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < xs.length+3))
    · simp
  have eq (s : Finset (Ids rs)) := Bits.gramRecover_spec (keys_all xs r) (indices_all rs)
    (height xs.length) _ _ (small s) (bound s)
  simp only [scalarPacket,wordPacket,Bits.solveWords,eq,add_assoc]

def scalarCluster {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : Fin n → Fin n :=
  (checked (scalarRoutine (List.finRange n) r) G.pos G.neg).1

theorem scalarCluster_eq {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    scalarCluster G r = cluster G r := by
  have all : ∀ j : Fin n, j ∈ List.finRange n := by simp
  have h (B : ℕ) (hb : B ≤ (List.finRange n).length) :
      scalarRoutine (List.finRange n) r (rows (List.finRange n) G.pos G.neg B r) =
      wordRoutine (List.finRange n) r (rows (List.finRange n) G.pos G.neg B r) := by
    have sm := rows_small all (List.nodup_finRange n) G.pos G.neg B r hb
    simp only [scalarRoutine,wordRoutine,scalarPacket_eq _ _ _ sm]
  rw [← wordCluster_eq,scalarCluster,wordCluster,checked_congr _ _ _ _ h]

open Rate in
theorem gram_power {m l M H : ℕ} (big : 512 ≤ H) (hm : m ≤ H) (hl : l ≤ H) (hc : M ≤ H) :
    Bits.gramFee m l M ≤ H^21 := by
  have two : 2 ≤ H := by omega
  have one : 1 ≤ H^0 := by simp
  have width := times (small hm) (plus two (plus two (small hc) (small hc)) one)
  have scalar := times (small big) (raise (plus two width one) 3)
  have count := plus two (raise (small hl) 2) (small hl)
  exact (times count (times (small hm) (plus two scalar scalar))).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

open Rate in
theorem gram_budget (xs : List V) (pos neg : V → Finset V) (r B : ℕ) :
    Bits.gramFee (Fintype.card (Ids (rows xs pos neg B r))) (keys xs r).length
      (height xs.length) ≤ (xs.length+524288)^(84*r+357) := by
  let n := xs.length
  let N := n+524288
  let k := 4*r+17
  let rs := rows xs pos neg B r
  have two : 2 ≤ N := by unfold N; omega
  have base : n ≤ N^1 := small (by unfold N; omega)
  have one : 1 ≤ N^0 := by simp
  have m : Fintype.card (Ids rs) ≤ N^k := by
    have h : rs.length ≤ N^(4*r+16) := (rows_bound xs pos neg B r).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (questions_power n r))
    simp only [Ids,Fintype.card_coe]
    exact ((List.toFinset_card_le rs).trans h).trans (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
  have p : (keys xs r).length ≤ N^k := by
    simp only [keys,List.length_map,List.length_attach]
    have h := times (raise (plus two (raise base 2) one) r) (raise base 4)
    exact (columns_bound xs r).trans (h.trans (Nat.pow_le_pow_right (by omega)
      (by unfold k; rw [show max (1*2 : ℕ) 0 + 1 = 3 by decide]; omega)))
  have coef : height n ≤ N^k :=
    (times (small (show n+3 ≤ N by unfold N; omega)) (small (show n+1 ≤ N by unfold N; omega))).trans
      (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
  have high : 512 ≤ N^k := (small (show 512 ≤ N by unfold N; omega)).trans
    (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
  have out := gram_power high m p coef
  rw [← pow_mul,show k*21 = 84*r+357 by unfold k; ring] at out
  exact out

def scalarWork (xs : List V) (pos neg : V → Finset V) (r : ℕ) :=
  ∑ B ∈ Finset.range (xs.length+1), (scalarPacket xs r (rows xs pos neg B r)).2

theorem scalar_all (all : ∀ j, j ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    scalarWork vs pos neg r ≤ (vs.length+524288)^(3388*r+16938) := by
  have per (B : ℕ) (h : B ∈ Finset.range (vs.length+1)) :
      (scalarPacket vs r (rows vs pos neg B r)).2 ≤
        (wordPacket vs r (rows vs pos neg B r)).2 + (vs.length+524288)^(84*r+357) := by
    rw [scalarPacket_eq _ _ _ (rows_small all nd pos neg B r (Nat.le_of_lt_succ (Finset.mem_range.mp h)))]
    exact Nat.add_le_add_left (gram_budget vs pos neg r B) _
  refine (Finset.sum_le_sum per).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
  have z : (vs.length+524288)^(84*r+357) ≤ (vs.length+524288)^(84*r+357) := le_rfl
  have fees := Rate.times (Rate.small (show vs.length+1 ≤ vs.length+524288 by omega)) z
  exact (Rate.plus (by omega : 2 ≤ vs.length+524288) (word_all all nd pos neg r) fees).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

/-- The arithmetic counter covers the weak search, binary Cramer batches
and Gram construction. This is a partial cost bound for the full program. -/
theorem scalar_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    (G.maxCost (scalarCluster G r) : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    scalarWork (List.finRange n) G.pos G.neg r ≤ (n+524288)^(3388*r+16938) := by
  intro r
  refine ⟨?_,?_⟩
  · rw [scalarCluster_eq]; exact deterministic_fin G ε he q
  · simpa only [List.length_finRange] using
      scalar_all (by simp : ∀ j : Fin n, j ∈ List.finRange n) (List.nodup_finRange n) G.pos G.neg r

#print axioms scalarCluster_eq
#print axioms scalar_all
#print axioms scalar_fin
end CorrelationClustering.Astra.Exec
