import CorrelationClustering.AstraWordJobs

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sortedPairs (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (Q : Finset (Fin n)) :=
  let qs := enumerate xs Q
  let ps := qs.product qs
  (meterSort (edgeProbe get) ps.length ps).1.1

theorem sortedPairs_le (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (Q : Finset (Fin n)) : (sortedPairs xs get Q).length ≤ xs.length^2 := by
  let qs := enumerate xs Q
  let ps := qs.product qs
  let f := fun t : (Fin n × Fin n) × (Fin n × Fin n) => (edgeProbe get t.1 t.2).2
  have upper (p) : f p ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ p)
  have cap (a b) : (edgeProbe get a b).2 ≤ Finset.univ.sup f := upper (a,b)
  have eq := (meterSort_spec (edgeProbe get) _ cap ps.length ps).1
  change (meterSort (edgeProbe get) ps.length ps).1.1.length ≤ _
  rw [eq,(sortCount_spec _ _ ps le_rfl).1,List.length_mergeSort]
  have len : qs.length ≤ xs.length := List.length_filter_le _ _
  rw [show ps.length = qs.length*qs.length from List.length_product _ _,sq]
  exact Nat.mul_le_mul len len

#print axioms sortedPairs_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def treeFuel (m : ℕ) := m^2 * (2+2*m) * (m+1)

def treeCapBits (m : ℕ) :=
  let a := m*(m+1)
  let t := treeFuel m
  History.fee a a + (t*(a*(a+1)+t*(a+1)+a+3)+1)

/-- The controller is fed the exact sorted list from indexedBranch. -/
def tapeTree (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (Q : Finset (Fin n)) :=
  let ps := sortedPairs xs get Q
  let b := labelWidth n
  let w := (n*b).size
  let k := ps.length*(2+2*xs.length)
  let st := simulate (Words.compile (w := w) 0 b (storeLabels (fun x : Fin n => some x))) (n*b)
    (.idle (List.finRange n)) []
  let kr := simulate (Words.compile (w := w) 0 b (findProgram xs)) (k*b) (.idle (.pair ps ∅)) st.1.2
  ((match kr.1.1 with
    | .idle (.pair [] F) => F
    | _ => ∅),st.2+kr.2)

theorem tapeTree_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (Q : Finset (Fin n)) :
    let a := tapeTree xs get Q
    a.1 = layerTree xs get Q ∧
    a.1 = (repSweep xs (sortedPairs xs get Q) ∅ (xs.map (fun x => (x,x)))).1 ∧
    a.2 ≤ treeCapBits xs.length := by
  intro a
  let ps := sortedPairs xs get Q
  obtain ⟨eq,_,same,st,kr⟩ := kruskal_tape all ps
  have h : a.1 = (kruskal ps ∅ id).1 := by
    dsimp only [ps] at eq
    simp only [a,tapeTree,eq,ps]
  refine ⟨h.trans same,h.trans (repSweep_tree all ps).1.symm,(Nat.add_le_add st kr).trans ?_⟩
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have hb : labelWidth n ≤ xs.length+1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have ha := Nat.mul_le_mul hn hb
  have hw : (n*labelWidth n).size ≤ xs.length*(xs.length+1) :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ha
  have ht : ps.length*(2+2*xs.length)*labelWidth n ≤ treeFuel xs.length :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (sortedPairs_le xs get Q)) hb
  unfold treeCapBits History.fee
  dsimp only
  gcongr

#print axioms tapeTree_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def tablesCap (m : ℕ) := jobCap m + treeCapBits m

theorem tablesCap_le (m : ℕ) : tablesCap m ≤ (m+2)^14 := by
  unfold tablesCap jobCap treeCapBits treeFuel History.fee
  dsimp only
  ring_nf
  omega

#print axioms tablesCap_le
end CorrelationClustering.Astra.Exec.Bits.Radial
