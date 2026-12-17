import CorrelationClustering.AstraMixTraffic
import CorrelationClustering.AstraRunControl

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem layer_scale (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u L k M : ℕ) (child : Finset (Fin n) → Result (Fin n)) (next : Resume (Fin n))
    (fee : ℕ → ℕ → ℕ) (C here later : ℕ) (cc : Finset (Fin n) → ℕ)
    (hl : ∀ g c, here ≤ C * fee g c) (hc : ∀ P, cc P ≤ C * (child P).2)
    (hn : later ≤ C * (next (layerHeavy xs get S m u L k M child).1
      (enumerate xs (layerHeavy xs get S m u L k M child).2)
      (layerTree xs get (layerHeavy xs get S m u L k M child).2)).2) :
    here + ((layerSets xs get S m u L k M).map cc).sum +
      (if 1 < (layerHeavy xs get S m u L k M child).2.card then later else 0) ≤
    C * (indexedLayer xs get S m u L k M child next fee).1.2 := by
  have sum (ps : List (Finset (Fin n))) :
      (ps.map cc).sum ≤ C * (ps.map (fun P => (child P).2)).sum := by
    induction ps with
    | nil => simp
    | cons P ps ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
      exact Nat.add_le_add (hc _) ih
  have pay := sum (layerSets xs get S m u L k M)
  simp only [indexedLayer,layerHeavy,layerSets,layerTree,runJobs,List.map_map,Function.comp_def] at pay hn ⊢
  rw [mul_add,mul_add]
  refine Nat.add_le_add (Nat.add_le_add (hl _ _) pay) ?_
  unfold indexedBranch
  split
  · exact hn
  · exact Nat.zero_le _

#print axioms layer_scale
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

/-- Extra matrix keys and rational payloads read in conditional queries.
The initial query has a zero bill. Each heavy edge extends the bill for its descendants. -/
def executeTraffic (xs : List (Fin n)) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → ReadBill n → ℕ
  | 0, _, _, _, _, _ => 0
  | r+1, S, K, Z, w, bill =>
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let d := fun i j => (get i j).1
    let M := (thresholdWord B Z r).1
    let child := fun P => indexedExecute xs B k r P p.2.1 p.2.1 w
    let h := layerHeavy xs get S m p.1 p.2.1 k M child
    let tree := layerTree xs get h.2
    tableTraffic xs bill +
      ((layerSets xs get S m p.1 p.2.1 k M).map
        (fun P => executeTraffic xs B k r P p.2.1 p.2.1 w bill)).sum +
      (if 1 < h.2.card then
        let l := (enumerate xs h.2).toFinset.card
        executeTraffic xs B k r h.1 l p.2.2 (Mix.prepare xs w d tree l).1
          (queryTraffic get bill (Mix.edges xs tree).1)
       else 0)

theorem executeTraffic_le (xs : List (Fin n)) (B k s : ℕ) (S : Finset (Fin n))
    (K Z : ℕ) (w : Query (Fin n)) (bill : ReadBill n)
    (h : ∀ c, bill c ≤ trafficFactor n xs.length * (w c).2) :
    executeTraffic xs B k s S K Z w bill ≤
      trafficFactor n xs.length * (indexedExecute xs B k s S K Z w).2 := by
  induction s generalizing S K Z w bill with
  | zero => simp [executeTraffic]
  | succ r ih =>
    rw [executeTraffic,indexedExecute]
    apply layer_scale
    · intro g c
      exact (tableTraffic_le xs w bill _ h).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    · intro P
      exact ih P _ _ w bill h
    · apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      apply ih
      exact queryTraffic_le xs w bill h _ _

#print axioms executeTraffic_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

def startTraffic {n : ℕ} (B r : ℕ) (read : Query (Fin n)) :=
  let xs := List.finRange n
  let p := (startWord xs.length r).1
  executeTraffic xs B p.1 r xs.toFinset 1 p.2 read (fun _ => 0)

def dispatchTraffic {n : ℕ} [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :=
  match (searchDB db r h n le_rfl).1 with
  | none => 0
  | some a =>
    if n = 0 then 0 else if a.B = 0 then 0 else startTraffic a.B r a.read

theorem dispatchTraffic_le [DecidableEq (Fin n)] (db : List (Read.Block n))
    (r : ℕ) (h : aligned db r) :
    dispatchTraffic db r h ≤ trafficFactor n n * (indexedDispatch db r h).2 := by
  dsimp only [dispatchTraffic,indexedDispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => exact Nat.zero_le _
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz,hn]
    simp only [hz,hn,if_false,indexedFinish,startTraffic]
    apply le_trans (executeTraffic_le (List.finRange n) a.B _ r _ _ _ a.read (fun _ => 0)
      (fun _ => Nat.zero_le _))
    rw [List.length_finRange]
    apply Nat.mul_le_mul_left
    omega

#print axioms dispatchTraffic_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

def runTraffic (G : SignedGraph (Fin n)) (r : ℕ) :=
  @dispatchTraffic n (binaryEq n) (reload G r).1 r (reload_aligned G r)

theorem runTraffic_le (G : SignedGraph (Fin n)) (r : ℕ) :
    runTraffic G r ≤ trafficFactor n n * (indexedRun G r).2 := by
  apply (@dispatchTraffic_le n (binaryEq n) (reload G r).1 r (reload_aligned G r)).trans
  apply Nat.mul_le_mul_left
  dsimp only [indexedRun]
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega))

#print axioms runTraffic_le
end CorrelationClustering.Astra.Exec.Bits.Radial
