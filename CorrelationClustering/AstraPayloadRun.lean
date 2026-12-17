import CorrelationClustering.AstraPayloadLayer
import CorrelationClustering.AstraTrafficRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem layerPayload_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (w : Query (Fin n)) (S : Finset (Fin n)) (K Z k M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) (next : Resume (Fin n))
    (hk : K ≤ xs.length + Z) :
    let m := (count K Z).1
    let p := (scaleWord k Z).1
    let get := (meterMatrix xs w).1
    let a := indexedLayer xs (withBits get) S m p.1 p.2.1 k M child next (fun _ _ => 0)
    a.2.2 ≤ 2 * reserve xs.length (indexedLayer xs get S m p.1 p.2.1 k M child next (fun _ _ => 0)).2.1
      (measuredRoom xs get m k Z).1 := by
  intro m p get a
  obtain ⟨_,_,b⟩ := twiceLayer xs get S m p.1 p.2.1 k M child next (fun _ _ => 0)
  have pay := (indexed_reserve all nd w S K Z k M child next (fun _ _ => 0) hk).2
  dsimp only [a]
  unfold get
  rw [(measuredRoom_spec all w m k Z).1]
  exact b.trans (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans pay))

#print axioms layerPayload_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

def executePayload (xs : List (Fin n)) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → ℕ
  | 0, _, _, _, _ => 0
  | r+1, S, K, Z, w =>
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let d := fun i j => (get i j).1
    let M := (thresholdWord B Z r).1
    let child := fun P => indexedExecute xs B k r P p.2.1 p.2.1 w
    let h := layerHeavy xs get S m p.1 p.2.1 k M child
    let tree := layerTree xs get h.2
    (indexedLayer xs (withBits get) S m p.1 p.2.1 k M child
      (fun A qs tree =>
        let l := qs.toFinset.card
        let a := Mix.prepare xs w d tree l
        payList (indexedExecute xs B k r A l p.2.2 a.1) a.2) (fun _ _ => 0)).2.2 +
      ((layerSets xs get S m p.1 p.2.1 k M).map
        (fun P => executePayload xs B k r P p.2.1 p.2.1 w)).sum +
      (if 1 < h.2.card then
        let l := (enumerate xs h.2).toFinset.card
        executePayload xs B k r h.1 l p.2.2 (Mix.prepare xs w d tree l).1
       else 0)

theorem executePayload_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (B k s : ℕ) (S : Finset (Fin n))
    (K Z : ℕ) (w : Query (Fin n)) (hk : K ≤ xs.length + Z) :
    executePayload xs B k s S K Z w ≤
      2 * (indexedExecute xs B k s S K Z w).2 := by
  induction s generalizing S K Z w with
  | zero => simp [executePayload]
  | succ r ih =>
    rw [executePayload,indexedExecute]
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let t := thresholdWord B Z r
    let get := (meterMatrix xs w).1
    let child := fun P => indexedExecute xs B k r P p.2.1 p.2.1 w
    let next : Resume (Fin n) := fun A qs tree =>
      let l := qs.toFinset.card
      let a := Mix.prepare xs w (fun i j => (get i j).1) tree l
      payList (indexedExecute xs B k r A l p.2.2 a.1) a.2
    let g := (indexedLayer xs get S m p.1 p.2.1 k t.1 child next (fun _ _ => 0)).2.1
    let c := (indexedGrid xs get S m p.1 p.2.1 k t.1).1.2
    let amount := 1+xs.length*xs.length+m+k*(2*k)+g+t.2+(scaleWord k Z).2+c+
      reserve xs.length g (measuredRoom xs get m k Z).1+(meterMatrix xs w).2
    apply layer_scale xs get S m p.1 p.2.1 k t.1 child next (fun _ _ => amount)
    · intro _ _
      apply (layerPayload_le all nd w S K Z k t.1 child next hk).trans
      exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    · intro P
      exact ih P _ _ w (Nat.le_add_left _ _)
    · apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      exact ih _ _ _ _ ((Ratio.size_bound all _).trans (Nat.le_add_right _ _))

#print axioms executePayload_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

def startPayload {n : ℕ} (B r : ℕ) (read : Query (Fin n)) :=
  let xs := List.finRange n
  let p := (startWord xs.length r).1
  executePayload xs B p.1 r xs.toFinset 1 p.2 read

def dispatchPayload {n : ℕ} [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :=
  match (searchDB db r h n le_rfl).1 with
  | none => 0
  | some a =>
    if n = 0 then 0 else if a.B = 0 then 0 else startPayload a.B r a.read

theorem dispatchPayload_le [DecidableEq (Fin n)] (db : List (Read.Block n))
    (r : ℕ) (h : aligned db r) :
    dispatchPayload db r h ≤ 2 * (indexedDispatch db r h).2 := by
  dsimp only [dispatchPayload,indexedDispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => exact Nat.zero_le _
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz,hn]
    simp only [hz,hn,if_false,indexedFinish,startPayload]
    apply le_trans (executePayload_le (by simp) (List.nodup_finRange n) a.B _ r _ _ _ a.read
      (by simp only [List.length_finRange]; omega))
    apply Nat.mul_le_mul_left
    omega

#print axioms dispatchPayload_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

def runPayload (G : SignedGraph (Fin n)) (r : ℕ) :=
  @dispatchPayload n (binaryEq n) (reload G r).1 r (reload_aligned G r)

theorem runPayload_le (G : SignedGraph (Fin n)) (r : ℕ) :
    runPayload G r ≤ 2 * (indexedRun G r).2 := by
  apply (@dispatchPayload_le n (binaryEq n) (reload G r).1 r (reload_aligned G r)).trans
  apply Nat.mul_le_mul_left
  dsimp only [indexedRun]
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega))

#print axioms runPayload_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem payload_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := indexedRun G r
    (G.maxCost a.1 : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((combinedAudit G r + runPayload G r : ℕ) : ℝ) ≤
      2 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  obtain ⟨approx,base⟩ := traffic_rate G ε he q
  refine ⟨approx,fun hn => ?_⟩
  have p := runPayload_le G r
  have h : runPayload G r ≤ (binaryWork G r)^2 := by
    apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    rw [indexedRun_eq] at p
    unfold binaryWork
    omega
  have b : (runPayload G r : ℝ) ≤ ((n : ℝ)^(1600720/δ))^2 := by
    apply (Nat.cast_le.mpr h).trans
    push_cast
    exact pow_le_pow_left₀ (by positivity) (binary_rate G hn δ (lt_min he one_pos) (min_le_right _ _)) 2
  rw [Nat.cast_add,two_mul]
  exact add_le_add (base hn) b

#print axioms payload_rate
end CorrelationClustering.Astra.Exec.Bits.Radial
