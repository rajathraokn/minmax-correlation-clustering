import CorrelationClustering.AstraMassScan
import CorrelationClustering.AstraAddressBits

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {n : ℕ}

def inputTapes (G : SignedGraph (Fin n)) (r : ℕ) :=
  let xs := List.finRange n
  (List.range (n+1)).map fun B =>
    let rs := rows xs G.pos G.neg B r
    indexTape rs xs r (indices rs,keys xs r)

theorem inputTapes_le (G : SignedGraph (Fin n)) (r : ℕ) :
    let ss := inputTapes G r
    Bits.massBits ss + ss.length ≤ (n+524288)^(384*r+1922) := by
  let N := n+524288
  let b := N^(384*r+1920)
  have size (ss : List Bits.StreamBits) (h : ∀ s ∈ ss, s.length ≤ b) :
      Bits.massBits ss ≤ ss.length*b := by
    induction ss with
    | nil => simp [Bits.massBits]
    | cons s ss ih =>
      have t := ih (fun u l => h u (List.mem_cons_of_mem _ l))
      have a := h s List.mem_cons_self
      simp only [Bits.massBits,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega
  have mass := size (inputTapes G r) (by
    intro s h
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp h
    exact (indexTape_fin G r B (Nat.le_of_lt_succ (List.mem_range.mp hB))).2)
  have le : (inputTapes G r).length ≤ N := by simp [inputTapes,N]
  have two : 2 ≤ N := by unfold N; omega
  have z := mass.trans (Rate.times (Rate.small le) (le_refl (N^(384*r+1920))))
  exact (Rate.plus two z (Rate.small le)).trans (Nat.pow_le_pow_right (by omega) (by omega))

def pivotTransfers (G : SignedGraph (Fin n)) (r : ℕ) :=
  allPivotStore (List.finRange n) G.pos G.neg r

theorem volume_le (G : SignedGraph (Fin n)) (r : ℕ) :
    let ss := inputTapes G r
    (vertexRun G r).2 + (pivotTransfers G r + (Bits.massBits ss + ss.length)) ≤ addressRoom n r := by
  have two : 2 ≤ n+524288 := by omega
  have p := allPivotStore_le (by simp : ∀ i : Fin n, i ∈ List.finRange n)
    (List.nodup_finRange n) G.pos G.neg r
  rw [List.length_finRange] at p
  have a := Rate.plus two (vertexRun_spec G r).2 (Rate.plus two p (inputTapes_le G r))
  unfold addressRoom
  exact a.trans (Nat.pow_le_pow_right (by omega) (by omega))

def copyIndices (G : SignedGraph (Fin n)) (r : ℕ) :=
  Bits.dynamicPass (inputTapes G r)

theorem copyIndices_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    (copyIndices G r).1 = (inputTapes G r).map some ∧
    (copyIndices G r).2 ≤ addressWork n r := by
  let ss := inputTapes G r
  have two : 2 ≤ n+524288 := by omega
  have len : (Bits.massBits ss + ss.length)*2 ≤ addressRoom n r :=
    (Rate.times (inputTapes_le G r) (Rate.small two)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have fit : Bits.massBits ss < 2^addressBits n r :=
    (show Bits.massBits ss ≤ addressRoom n r by omega).trans_lt (addressBits_fit _ _)
  obtain ⟨eq,le⟩ := Bits.dynamicPass_spec ss fit
  rw [← mul_assoc] at le
  exact ⟨eq,le.trans (Nat.mul_le_mul_right _ len)⟩

#print axioms volume_le
#print axioms copyIndices_spec
end CorrelationClustering.Astra.Exec
