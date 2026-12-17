import CorrelationClustering.AstraJobBill
import CorrelationClustering.AstraIndexedRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- A mathematical sum of charges on the same calls, not a second algorithm to run. -/
def layerAudit (xs : List (Fin n)) (read : Query (Fin n)) (S : Finset (Fin n)) (K Z k M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) (next : Resume (Fin n))
    (bill : Finset (Fin n) → ℕ) (audit : Resume (Fin n)) :=
  let m := (count K Z).1
  let p := (scaleWord k Z).1
  let get := (meterMatrix xs read).1
  let d := (readMatrix xs read).1
  let a := indexedLayer xs get S m p.1 p.2.1 k M child next (fun _ _ => 0)
  let grid := (indexedGrid xs get S m p.1 p.2.1 k M).1.1.1
  let U := grid.1.2
  let ps := grid.2
  let tab := runJobs xs U ps child
  let H := U.filter (fun v => tab.1 v = blank ps)
  let Q := (indexedPack xs get p.1 (enumerate xs H)).1.1
  (measuredRoom xs get m k Z).2 + windowBill xs d S K Z k M + a.2.2 +
    ((distinctCount (jobs xs U ps)).1.map bill).sum + (indexedBranch xs get H Q audit).1.1.2

theorem layerAudit_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (S : Finset (Fin n)) (K Z k M : ℕ) (hk : K ≤ xs.length + Z)
    (child : Finset (Fin n) → Result (Fin n)) (next : Resume (Fin n))
    (bill : Finset (Fin n) → ℕ) (audit : Resume (Fin n)) (fee : ℕ → ℕ → ℕ)
    (pay : ∀ g c, reserve xs.length g (room xs (readMatrix xs read).1 (count K Z).1 k Z) ≤ fee g c)
    (small : ∀ P, bill P ≤ 2*(child P).2)
    (large : ∀ A qs tree, (audit A qs tree).2 ≤ 2*(next A qs tree).2) :
    let p := (scaleWord k Z).1
    let a := indexedLayer xs (meterMatrix xs read).1 S (count K Z).1 p.1 p.2.1 k M child next fee
    layerAudit xs read S K Z k M child next bill audit ≤ 2*a.1.2 := by
  intro p a
  let m := (count K Z).1
  let get := (meterMatrix xs read).1
  let grid := indexedGrid xs get S m p.1 p.2.1 k M
  let U := grid.1.1.1.1.2
  let ps := grid.1.1.1.2
  let tab := runJobs xs U ps child
  let H := U.filter (fun v => tab.1 v = blank ps)
  let Q := (indexedPack xs get p.1 (enumerate xs H)).1.1
  have c := (indexed_allowance all nd read S K Z k M child next fee hk).2
  have x := c.trans (Nat.mul_le_mul_left 2 (pay a.2.1 grid.1.2))
  have y := jobBill xs U ps child bill small
  have z := branchBill xs get H Q next audit large
  change _ ≤ 2*(fee a.2.1 grid.1.2 + tab.2.1 + (indexedBranch xs get H Q next).1.1.2)
  rw [mul_add,mul_add]
  exact Nat.add_le_add (Nat.add_le_add x y) z

#print axioms layerAudit_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

def executeAudit (xs : List (Fin n)) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → ℕ
  | 0, _, _, _, _ => 0
  | r+1, S, K, Z, w =>
    let p := scaleWord k Z
    let tab := meterMatrix xs w
    let d := fun i j => (tab.1 i j).1
    let u := thresholdWord B Z r
    layerAudit xs w S K Z k u.1
      (fun P => indexedExecute xs B k r P p.1.2.1 p.1.2.1 w)
      (fun A qs tree =>
        let l := qs.toFinset.card
        let a := Mix.prepare xs w d tree l
        payList (indexedExecute xs B k r A l p.1.2.2 a.1) a.2)
      (fun P => executeAudit xs B k r P p.1.2.1 p.1.2.1 w)
      (fun A qs tree =>
        let l := qs.toFinset.card
        let a := Mix.prepare xs w d tree l
        (id,executeAudit xs B k r A l p.1.2.2 a.1))

theorem executeAudit_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) (hk : K ≤ xs.length + Z) :
    executeAudit xs B k s S K Z w ≤ 2*(indexedExecute xs B k s S K Z w).2 := by
  induction s generalizing S K Z w with
  | zero => simp [executeAudit]
  | succ r ih =>
    rw [executeAudit,indexedExecute]
    apply layerAudit_le all nd w S K Z k _ hk
    · intro g c
      rw [(measuredRoom_spec all w _ _ _).1]
      exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    · intro P
      exact ih P _ _ w (Nat.le_add_left _ _)
    · intro A qs tree
      apply le_trans (ih A qs.toFinset.card _ _
        ((Ratio.size_bound all qs.toFinset).trans (Nat.le_add_right _ _)))
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

#print axioms executeAudit_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open Mix

def startAudit {n : ℕ} (B r : ℕ) (read : Query (Fin n)) :=
  let xs := List.finRange n
  let p := startWord xs.length r
  executeAudit xs B p.1.1 r xs.toFinset 1 p.1.2 read

def dispatchAudit {n : ℕ} [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :=
  match (searchDB db r h n le_rfl).1 with
  | none => 0
  | some a =>
    if n = 0 then 0 else if a.B = 0 then 0 else
      startAudit a.B r a.read

theorem dispatchAudit_le {n : ℕ} [DecidableEq (Fin n)] (db : List (Read.Block n))
    (r : ℕ) (h : aligned db r) :
    dispatchAudit db r h ≤ 2*(indexedDispatch db r h).2 := by
  dsimp only [dispatchAudit,indexedDispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => exact Nat.zero_le _
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz,hn]
    simp only [hn,hz,if_false,indexedFinish,startAudit]
    apply le_trans (executeAudit_le (by simp) (List.nodup_finRange n) _ _ _ _ _ _ _ (by
      simp only [List.length_finRange]
      omega))
    apply Nat.mul_le_mul_left
    omega

#print axioms dispatchAudit_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial

def roundingAudit {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :=
  @dispatchAudit n (binaryEq n) (reload G r).1 r (reload_aligned G r)

theorem roundingAudit_le {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    roundingAudit G r ≤ 2*(indexedRun G r).2 := by
  apply (@dispatchAudit_le n (binaryEq n) (reload G r).1 r (reload_aligned G r)).trans
  apply Nat.mul_le_mul_left
  dsimp only [indexedRun]
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega))

#print axioms roundingAudit_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial

theorem rounding_rate {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := indexedRun G r
    (G.maxCost a.1 : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → (roundingAudit G r : ℝ) ≤ 2*(n : ℝ)^(1600720/δ)) := by
  intro δ r a
  have eq : a = traceRun G r := (indexedRun_eq G r).trans (traceRun_eq G r).symm
  obtain ⟨approx,cost⟩ := trace_any G ε he q
  rw [eq]
  refine ⟨approx,fun hn => ?_⟩
  have h : roundingAudit G r ≤ 2*a.2 := roundingAudit_le G r
  rw [eq] at h
  exact (Nat.cast_le.mpr h).trans (by push_cast; exact mul_le_mul_of_nonneg_left (cost hn) (by norm_num))

#print axioms rounding_rate
end CorrelationClustering.Astra.Exec.Bits.Radial
