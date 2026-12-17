import CorrelationClustering.AstraDeviceStagedGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Sum only the input preparation, matrix comparison and handoff costs on the indexed recursion tree. -/
def stageTree (xs : List (Fin n)) (B k : ℕ) :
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
    (stageTime w Z+1+(matrixTime get p.1+1)) +
      ((layerSets xs get S m p.1 p.2.1 k M).map
        (fun P => stageTree xs B k r P p.2.1 p.2.1 w)).sum +
      (if 1 < h.2.card then
        let l := (enumerate xs h.2).toFinset.card
        stageTree xs B k r h.1 l p.2.2 (Mix.prepare xs w d tree l).1
       else 0)

theorem stage_tree {xs : List (Fin n)} (eq : xs = List.finRange n)
    (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    stageTree xs B k s S K Z w ≤ 2 * (indexedExecute xs B k s S K Z w).2 := by
  subst xs
  induction s generalizing S K Z w with
  | zero => simp [stageTree]
  | succ r ih =>
    rw [stageTree,indexedExecute]
    apply layer_scale
    · intro g c
      unfold reserve
      have h := matrix_allowance List.mem_finRange w (count K Z).1 k Z
      have t := stored_allowance w (count K Z).1 k Z
      dsimp only at h t
      omega
    · intro P
      exact ih P _ _ w
    · apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      apply ih

#print axioms stage_tree
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def stageStart (B r : ℕ) (read : Query (Fin n)) :=
  let xs := List.finRange n
  let p := (startWord xs.length r).1
  stageTree xs B p.1 r xs.toFinset 1 p.2 read

def stageDispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :=
  match (searchDB db r h n le_rfl).1 with
  | none => 0
  | some a =>
    if n = 0 then 0 else if a.B = 0 then 0 else stageStart a.B r a.read

theorem stage_dispatch [DecidableEq (Fin n)] (db : List (Read.Block n))
    (r : ℕ) (h : aligned db r) :
    stageDispatch db r h ≤ 2 * (indexedDispatch db r h).2 := by
  dsimp only [stageDispatch,indexedDispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => exact Nat.zero_le _
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz,hn]
    simp only [hz,hn,if_false,indexedFinish,stageStart]
    apply le_trans (stage_tree rfl a.B _ r _ _ _ a.read)
    apply Nat.mul_le_mul_left
    omega

#print axioms stage_dispatch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def stageBudget (G : SignedGraph (Fin n)) (r : ℕ) :=
  @stageDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)

/-- Only a reservation for preparing and comparing the stored matrix. A whole-program
simulation must still establish the call sites and prepare each input. -/
theorem stage_budget (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) :
    stageBudget G r ≤ (binaryWork G r)^2 := by
  have h : stageBudget G r ≤ 2 * (indexedRun G r).2 := by
    apply (@stage_dispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).trans
    apply Nat.mul_le_mul_left
    dsimp only [indexedRun]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega))
  apply h.trans
  rw [indexedRun_eq,sq]
  apply Nat.mul_le_mul
  · have a := pass_seed hn hr
    unfold passBudget at a
    have big : 1 ≤ 63*(n+2)^3 := Nat.succ_le_of_lt (by positivity)
    have := Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 big)
    unfold binaryWork
    omega
  · unfold binaryWork
    omega

#print axioms stage_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the reservations for the grid through the branch decision including stored inputs and rational comparisons. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem staged_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + stageBudget G r + 6177617 * codeBudget G r : ℕ) : ℝ) ≤
      6177627 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then stageBudget G j + 6177617 * codeBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 6177618 * (binaryWork G j)^2 := by
    unfold cost
    split
    · have h := stage_budget G hn ‹4 ≤ j›
      have g := code_budget G hn ‹4 ≤ j›
      omega
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 6177618 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = stageBudget G r + 6177617 * codeBudget G r := if_pos hr
  rw [Nat.add_assoc,← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+6177618 = 6177627 by norm_num] at steps
  exact steps hn

#print axioms staged_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
