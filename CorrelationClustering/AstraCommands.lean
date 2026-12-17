import CorrelationClustering.AstraWordTree
import CorrelationClustering.AstraWordControl

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def labelCommands (lab : Fin n → Option (Fin n)) (x : Fin n) :=
  let b := labelWidth n
  let w := (n*b).size
  let put := Words.compile (w := w) 0 b (storeLabels lab)
  let st := simulate put (n*b) (.idle (List.finRange n)) []
  simControl put (compileFee w b (fun _ => b+2)) (n*b) (.idle (List.finRange n)) [] +
    simControl (Words.compile (w := w) 0 b (readLabel x)) (compileFee w b (fun _ => 1))
      b (.idle none) st.1.2

theorem labelCommands_le (lab : Fin n → Option (Fin n)) (x : Fin n) :
    (tapeLabel lab x).2 + labelCommands lab x ≤ (n+2)^8 := by
  let b := labelWidth n
  let w := (n*b).size
  let st := simulate (Words.compile (w := w) 0 b (storeLabels lab)) (n*b)
    (.idle (List.finRange n)) []
  obtain ⟨_,store,read⟩ := labels_tape lab x
  apply (Nat.add_le_add (Nat.add_le_add store read) (labels_control lab x st.1.2)).trans
  let total (B W : ℕ) := History.fee W (n*B) + (B*(n*B*(W+1)+B*(W+1)+W+3)+1) +
    (n*B*(B+2+wordFee W+bitFee W B) + B*(1+wordFee W+bitFee W B))
  have hb : b ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hw : w ≤ n*(n+1) := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.mul_le_mul_left n hb)
  calc
    total b w ≤ total (n+1) (n*(n+1)) := by unfold total History.fee wordFee bitFee; gcongr
    _ ≤ _ := by unfold total History.fee wordFee bitFee; ring_nf; omega

#print axioms labelCommands_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def treeCommands (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (Q : Finset (Fin n)) :=
  let ps := sortedPairs xs get Q
  let b := labelWidth n
  let w := (n*b).size
  let k := ps.length*(2+2*xs.length)
  let put := Words.compile (w := w) 0 b (storeLabels (fun x : Fin n => some x))
  let st := simulate put (n*b) (.idle (List.finRange n)) []
  simControl put (compileFee w b (fun _ => b+2)) (n*b) (.idle (List.finRange n)) [] +
    simControl (Words.compile (w := w) 0 b (findProgram xs)) (compileFee w b (findFee n b))
      (k*b) (.idle (.pair ps ∅)) st.1.2

theorem treeCommands_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (Q : Finset (Fin n)) :
    (tapeTree xs get Q).2 + treeCommands xs get Q ≤ (xs.length+2)^12 := by
  have le := (kruskal_total all (sortedPairs xs get Q)).2.trans
    (kruskal_total_le all _ (sortedPairs_le xs get Q))
  simpa only [treeCommands,tapeTree,Nat.add_assoc] using le

#print axioms treeCommands_le
end CorrelationClustering.Astra.Exec.Bits.Radial
