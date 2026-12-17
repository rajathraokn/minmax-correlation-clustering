import CorrelationClustering.AstraPivotProbe

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ : Type*} [DecidableEq κ] {ks : List κ}
  {test : κ → κ → Bool × ℕ} {k : ℕ}

/-- A materialized list implementation of the pivot evaluator. Count the
actual search and sign tests and reserve one probe allowance per new cell. -/
def addressRun (ks : List κ) (cmp : κ → κ → Bool × ℕ) (k w : ℕ) :
    List κ → GridWords κ → Output
  | [], _ => ((1,1),0)
  | i::is, t =>
    let scan := probeScan cmp w t i ks
    match scan.1 with
    | none => ((0,1),scan.2)
    | some j =>
      let next := rowsOf ks fun u v => (cellProbe cmp w t i j u v).1
      let out := addressRun ks cmp k w is next
      let q := swapped cmp t i j i i
      let z := times (w+1) q.1 out.1
      let sign := cmp i j
      (if sign.1 then z.1 else flipWord z.1,
        out.2 + (ks.length^2*probeFee ks.length k + scan.2 + (q.2+sign.2)))

theorem addressRun_spec (all : ∀ i, i ∈ ks) (ok : KeyCost test k) (w : ℕ) (is : List κ)
    (A : Elim.Mat κ) (h : Elim.During ks w is A) :
    let z := addressRun ks test k w is (rowsOf ks (encodeMat A))
    z.1 = word (Elim.run ks is A) ∧
    z.2 ≤ (Elim.counted ks is A).2 * probeFee ks.length k := by
  induction is generalizing A with
  | nil => simp [addressRun,Elim.counted,Elim.run,word]
  | cons i is ih =>
    have small := (first_width h).2
    have search := probeScan_spec all ok (encodeMat A) w i ks
    obtain ⟨hit,le⟩ := search
    have tests : (fun j => nonzero w (encodeMat A j i)) =
        (fun j => decide (A j i ≠ 0)) := funext fun j => nonzero_spec (small j i)
    rw [tests] at hit
    have scan := le.trans (Nat.mul_le_mul_left ks.length
      (show readFee ks.length k ≤ probeFee ks.length k by unfold probeFee; omega))
    dsimp only
    rw [addressRun,hit,Elim.run,Elim.counted]
    cases chosen : ks.find? (fun j => decide (A j i ≠ 0)) with
    | none => exact ⟨rfl,scan.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    | some j =>
      have nz : A j i ≠ 0 := by simpa using List.find?_some chosen
      let B := Elim.exchange A i j
      have pivot : B i i ≠ 0 := by simpa [B,Elim.exchange] using nz
      have bound (u v) : Width w (B u v) := small _ _
      rw [Elim.During] at h
      have path := h.2 j chosen
      rw [Elim.table_eq all] at path
      have cells : (fun u v => (cellProbe test w (rowsOf ks (encodeMat A)) i j u v).1) =
          encodeMat (Elim.sweep B i) := by
        funext u v
        exact (cellProbe_spec all ok (encodeMat A) w i j u v).1.trans
          (pivotCell_spec w B i u v bound pivot).1
      obtain ⟨eq,cost⟩ := ih (Elim.sweep B i) path
      obtain ⟨v,q⟩ := swapped_spec all ok (encodeMat A) i j i i
      obtain ⟨sign,sg⟩ := ok i j
      have overhead : (swapped test (rowsOf ks (encodeMat A)) i j i i).2 +
          (test i j).2 ≤ probeFee ks.length k := by unfold probeFee; omega
      have prod := (times_spec (bound i i) (first_width path).1).1
      simp only [cells,Elim.table_eq all,Elim.table_size,v,sign,decide_eq_true_eq,eq]
      constructor
      · change (if i = j then (times (w+1) (word (B i i))
          (word (Elim.run ks is (Elim.sweep B i)))).1 else
          flipWord (times (w+1) (word (B i i)) (word (Elim.run ks is (Elim.sweep B i)))).1) = _
        rw [prod,flip_spec]
      · rw [add_mul,Nat.succ_mul,add_mul]
        exact Nat.add_le_add cost (Nat.add_le_add (Nat.add_le_add_left scan _) overhead)

#print axioms addressRun_spec
end CorrelationClustering.Astra.Exec.Bits

namespace CorrelationClustering.Astra.Exec
open LP Rate

theorem probe_power {V : Type*} [DecidableEq V] (xs : List V) (r : ℕ) :
    Bits.probeFee (keys xs r).length (5*r+6) ≤ (xs.length+524288)^(4*r+11) := by
  let N := xs.length+524288
  have two : 2 ≤ N := by unfold N; omega
  have one : 1 ≤ N^0 := by simp
  have n : xs.length ≤ N^1 := small (by unfold N; omega)
  have p : (keys xs r).length ≤ N^(3*r+4) := by
    simp only [keys,List.length_map,List.length_attach]
    exact (columns_bound xs r).trans
      (times (raise (plus two (raise n 2) one) r) (raise n 4))
  have keysLe : 5*r+6 ≤ N^(1+r) := by
    have grow : r+1 ≤ N^r := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left two r)
    exact (show 5*r+6 ≤ 6*(r+1) by omega).trans
      (times (small (by unfold N; omega)) grow)
  have read := times (small two) (plus two (times p keysLe) one)
  have swap := plus two (plus two keysLe keysLe) read
  have per := plus two (plus two (times (small two) keysLe)
    (times (small (show 4 ≤ N by omega)) swap)) (small two)
  exact per.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem all_probes {V : Type*} [DecidableEq V] (xs : List V) (pos neg : V → Finset V) (r : ℕ) :
    (∑ b ∈ Finset.range (xs.length+1), pivotCost xs r (rows xs pos neg b r)) *
      Bits.probeFee (keys xs r).length (5*r+6) ≤ (xs.length+524288)^(44*r+168) :=
  (times (pivot_all xs pos neg r) (probe_power xs r)).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms all_probes
end CorrelationClustering.Astra.Exec
