import CorrelationClustering.AstraRepWords
import CorrelationClustering.AstraTrafficRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- A complete store and read is charged on every call, even for repeated keys. -/
def tapeLabel (lab : Fin n → Option (Fin n)) (x : Fin n) :=
  let b := labelWidth n
  let w := (n*b).size
  let st := simulate (Words.compile (w := w) 0 b (storeLabels lab)) (n*b)
    (.idle (List.finRange n)) []
  let rd := simulate (Words.compile (w := w) 0 b (readLabel x)) b (.idle none) st.1.2
  ((match rd.1.1 with
    | .idle (some r) => labelDecode n r
    | _ => none),st.2+rd.2)

theorem tapeLabel_spec (lab : Fin n → Option (Fin n)) (x : Fin n) :
    (tapeLabel lab x).1 = lab x ∧ (tapeLabel lab x).2 ≤ (n+2)^8 := by
  obtain ⟨r,h,e⟩ := (labels_tape lab x).1
  refine ⟨?_,labels_tape_le lab x⟩
  simp only [tapeLabel,h,e]

#print axioms tapeLabel_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem coverMass (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (U : Finset (Fin n)) (L k j : ℕ) (T : Finset (Fin n)) :
    ((indexedCover xs get U L k j T).1.1.1.map (fun p => p.2.card)).sum ≤ T.card := by
  induction j generalizing T with
  | zero => simp [indexedCover]
  | succ j ih =>
    let p := indexedPartition xs get (enumerate xs U) T (2*k) L 1 2
    have sub : p.1.1.1.2 ⊆ T := Finset.filter_subset _ _
    have le := ih (T \ p.1.1.1.2)
    rw [Finset.card_sdiff sub] at le
    have size := Finset.card_le_card sub
    rw [indexedCover,List.map_cons,List.sum_cons]
    exact (Nat.add_le_add_left le _).trans (Nat.add_sub_of_le size).le

#print axioms coverMass
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def jobCap (m : ℕ) := m*((m+1)*((m+2)^8 + (m+m+3)))

def tapeJobs (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) :=
  let grid := indexedGrid xs get S m u L k M
  meterJobs xs grid.1.1.1.1.2 grid.1.1.1.2 (fun p => tapeLabel p.1)

theorem tapeJobs_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let grid := indexedGrid xs get S m u L k M
    let a := tapeJobs xs get S m u L k M
    a.1 = jobs xs grid.1.1.1.1.2 grid.1.1.1.2 ∧ a.2 ≤ jobCap xs.length := by
  intro grid a
  let U := grid.1.1.1.1.2
  let T := (indexedLight xs get U (256*u) M).1
  obtain ⟨e,b⟩ := meterJobs_spec all nd U grid.1.1.1.2 (fun p => tapeLabel p.1)
    ((n+2)^8) (fun _ _ x => tapeLabel_spec _ x)
  refine ⟨e,b.trans ?_⟩
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have s : n.size ≤ xs.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  have t := (coverMass xs get U L k k T).trans (Ratio.size_bound all T)
  apply Nat.mul_le_mul t
  have u' := Ratio.size_bound all U
  unfold vertexFee
  gcongr

#print axioms tapeJobs_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
