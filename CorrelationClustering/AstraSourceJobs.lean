import CorrelationClustering.AstraWireLabel
import CorrelationClustering.AstraSourceGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Reserve a full worst-case row scan, including every repeated store. -/
def prepaidLabel (lab : Fin n → Option (Fin n)) (x : Fin n) :=
  let v := chargedLabel lab x
  (v.1,v.2+sweepCap n)

theorem prepaidLabel_spec (lab : Fin n → Option (Fin n)) (x : Fin n) :
    (prepaidLabel lab x).1 = lab x ∧ (prepaidLabel lab x).2 ≤ (n+2)^8 := by
  refine ⟨(chargedLabel_spec lab x).1,?_⟩
  let b := labelWidth n
  let w := (n*b).size
  let st := simulate (Words.compile (w := w) 0 b (storeLabels lab)) (n*b)
    (.idle (List.finRange n)) []
  obtain ⟨_,store,read⟩ := labels_tape lab x
  have cap := Nat.add_le_add (Nat.add_le_add store read) (labels_control lab x st.1.2)
  have vs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs : sweepCap n ≤ n*(n*(n+n+3)) := by unfold sweepCap vertexFee; gcongr
  apply (Nat.add_le_add cap hs).trans
  let total (B W : ℕ) := History.fee W (n*B) + (B*(n*B*(W+1)+B*(W+1)+W+3)+1) +
    (n*B*(B+2+wordFee W+bitFee W B) + B*(1+wordFee W+bitFee W B))
  have hb : b ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hw : w ≤ n*(n+1) := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.mul_le_mul_left n hb)
  have ht : total b w ≤ total (n+1) (n*(n+1)) := by
    unfold total History.fee wordFee bitFee
    gcongr
  apply (Nat.add_le_add ht le_rfl).trans
  unfold total History.fee wordFee bitFee
  ring_nf
  omega

#print axioms prepaidLabel_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

variable {A : Type}

def sourcedLabel (s : LabelSource n A) (code : A → Option (Fin n)) (x : Fin n) :=
  let v := chargedLabel (fun i => code (sourceRead s i).1) x
  (v.1,v.2+sourceTraffic s code [])

theorem sourcedLabel_spec (s : LabelSource n A) (code : A → Option (Fin n))
    (h : s.rows.length ≤ n) (x : Fin n) :
    let a := sourcedLabel s code x
    a.1 = code (sourceValue s x) ∧
    a.2 ≤ (prepaidLabel (fun i => code (sourceValue s i)) x).2 ∧ a.2 ≤ (n+2)^8 := by
  have e := prepaidLabel_spec (fun i => code (sourceValue s i)) x
  have b := Nat.add_le_add (le_refl (chargedLabel (fun i => code (sourceValue s i)) x).2)
    (sweepCost_le s h)
  simp only [sourcedLabel,sourceTraffic_eq,fun i => (sourceRead_spec s i).1]
  exact ⟨e.1,b,b.trans e.2⟩

#print axioms sourcedLabel_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceJobs (xs : List (Fin n)) (U : Finset (Fin n))
    (ps : List (SourcePass n xs.length)) :=
  let rows := ps.flatMap fun p => (enumerate xs p.2).map fun c =>
    classScan xs U (wireLabel p.1.val id) c
  (rows.map Prod.fst,(rows.map Prod.snd).sum)

theorem sourceJobs_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (len : xs.length ≤ n) (U : Finset (Fin n)) (ps : List (SourcePass n xs.length)) :
    (sourceJobs xs U ps).1 = jobs xs U (ps.map viewPass) ∧
    (sourceJobs xs U ps).2 ≤
      ((ps.map viewPass).map (fun p => p.2.card)).sum * ((U.card+1)*((n+2)^8+vertexFee n)) := by
  induction ps with
  | nil => simp [sourceJobs,jobs]
  | cons p ps ih =>
    obtain ⟨e,c⟩ := ih
    have read (x : Fin n) := wireLabel_spec p.1.val id (p.1.property.le.trans len) x
    have scan := classScan_spec all nd U (wireLabel p.1.val id) (viewPass p).1
      ((n+2)^8) read
    simp only [sourceJobs,jobs,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,List.map_cons,List.sum_cons] at e c ⊢
    constructor
    · rw [e]
      congr 1
      apply List.map_congr_left
      intro x _
      exact (scan x).1
    · rw [Nat.add_mul]
      refine Nat.add_le_add ?_ c
      have s := Words.sum_le_length (enumerate xs p.2)
        (fun x => (classScan xs U (wireLabel p.1.val id) x).2)
        ((U.card+1)*((n+2)^8+vertexFee n)) (fun x _ => (scan x).2)
      rw [enumerate_length all nd] at s
      exact s

#print axioms sourceJobs_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem sourceGridJobs_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (len : xs.length ≤ n) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) :
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let a := sourceJobs xs grid.1.2 grid.2
    a.1 = (chargedJobs xs get S m u L k M).1 ∧ a.2 ≤ jobCap xs.length := by
  intro grid a
  let U := grid.1.2
  let T := (indexedLight xs get U (256*u) M).1
  obtain ⟨e,b⟩ := sourceJobs_spec all nd len U grid.2
  have eg := sourceGrid_spec xs get S m u L k M
  refine ⟨e.trans ?_,b.trans ?_⟩
  · rw [(chargedJobs_spec all nd get S m u L k M).1,← eg]
    rfl
  · have s : n.size ≤ xs.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans
      (by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n)))
    have t := (coverMass xs get U L k k T).trans (Ratio.size_bound all T)
    have ep : grid.2.map viewPass = (indexedCover xs get U L k k T).1.1.1 := by
      rw [← sourceCover_spec]
      rfl
    rw [ep]
    apply Nat.mul_le_mul t
    have u' := Ratio.size_bound all U
    have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
    unfold vertexFee
    gcongr

#print axioms sourceGridJobs_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
