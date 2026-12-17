import CorrelationClustering.AstraDeviceTreeSlice

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def startSlice (B r : ℕ) (read : Query (Fin n)) :=
  let xs := List.finRange n
  let p := (startWord xs.length r).1
  treeSlice xs B p.1 r xs.toFinset 1 p.2 read

def dispatchSlice [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :=
  match (searchDB db r h n le_rfl).1 with
  | none => 0
  | some a =>
    if n = 0 then 0 else if a.B = 0 then 0 else startSlice a.B r a.read

theorem dispatch_slice [DecidableEq (Fin n)] (db : List (Read.Block n))
    (r : ℕ) (h : aligned db r) :
    dispatchSlice db r h ≤ sliceFactor n (startWord n r).1.1 * (indexedDispatch db r h).2 := by
  dsimp only [dispatchSlice,indexedDispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => exact Nat.zero_le _
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz,hn]
    simp only [hz,hn,if_false,indexedFinish,startSlice]
    rw [List.length_finRange]
    apply le_trans (tree_slice (List.finRange n) a.B _ r _ _ _ a.read)
    apply Nat.mul_le_mul_left
    omega

def sliceConstant := 133651 * (800000000000000 * (524288^6+1))

theorem slice_seed (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) :
    sliceFactor n (startWord n r).1.1 ≤ sliceConstant * binaryWork G r := by
  have cap : (n+2)^12 ≤ seedFee n r := by
    apply le_trans _ (meterSeed (flagMeter n) hn hr)
    change _ ≤ flagLayerCap n
    unfold flagLayerCap flagWork
    dsimp only
    omega
  have le : (n+1)^7 ≤ binaryWork G r :=
    (Nat.pow_le_pow_left (by omega : n+1 ≤ n+2) 7).trans
      ((Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 12)).trans
        (cap.trans (by unfold binaryWork; omega)))
  apply le_trans _ (Nat.mul_le_mul_left sliceConstant le)
  have k := rounds_le (show 0 < n by omega)
  have h : (524288*(rounds n+1))^6+1 ≤ (524288^6+1)*(n+1)^6 := by
    rw [mul_pow,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (by exact Nat.succ_le_of_lt (by positivity))
  rw [(startWord_spec n r).1]
  apply le_trans (Nat.mul_le_mul_left 133651 (Nat.mul_le_mul_left 800000000000000
    (Nat.mul_le_mul_left (n+1) h)))
  unfold sliceConstant
  exact le_of_eq (by ring)

def runSlice (G : SignedGraph (Fin n)) (r : ℕ) :=
  @dispatchSlice n (binaryEq n) (reload G r).1 r (reload_aligned G r)

/-- Reservation on the indexed call tree. Input construction and caller transfers remain separate. -/
theorem run_slice (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) :
    runSlice G r ≤ sliceConstant * (binaryWork G r)^2 := by
  have h : runSlice G r ≤ sliceFactor n (startWord n r).1.1 * (indexedRun G r).2 := by
    apply (@dispatch_slice n (binaryEq n) (reload G r).1 r (reload_aligned G r)).trans
    apply Nat.mul_le_mul_left
    dsimp only [indexedRun]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega))
  apply h.trans
  rw [indexedRun_eq,sq,← Nat.mul_assoc]
  exact Nat.mul_le_mul (slice_seed G hn hr) (by unfold binaryWork; omega)

def suffixFee (n s : ℕ) := 133651*(800000000000000*((n+1)*s))

theorem slice_add (n k E s : ℕ) :
    133651*depthBound n k E 0 + suffixFee n s = 133651*depthBound n k E s := by
  unfold suffixFee depthBound
  ring

theorem slice_time (read : Query (Fin n)) (S : Finset (Fin n)) (B k countIn Z s : ℕ)
    (hk : countIn ≤ n+Z) :
    let xs := List.finRange n
    let E := (Mix.execute xs B k 2 S countIn Z read).2
    treeSlice xs B k 2 S countIn Z read + suffixFee n s = 133651*depthBound n k E s := by
  intro xs E
  have e := indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B k 2 S countIn Z read (by simpa using hk)
  rw [treeSlice,if_pos (by decide),e]
  exact slice_add n k E s

theorem slice_power (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) :
    runSlice G r ≤ sliceConstant * (n+524288)^(8890*r+44476) := by
  apply (run_slice G hn hr).trans
  apply Nat.mul_le_mul_left
  rw [show 8890*r+44476 = (4445*r+22238)*2 by omega,pow_mul]
  exact Nat.pow_le_pow_left (binaryWork_le G r) 2

/-- The extra charge covers the empty-tail depth-two reservations on the indexed tree. -/
theorem slice_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + runSlice G r : ℕ) : ℝ) ≤
      (9 + (sliceConstant : ℝ)) * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then runSlice G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ sliceConstant * (binaryWork G j)^2 := by
    unfold cost
    split
    · exact run_slice G hn ‹4 ≤ j›
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost sliceConstant 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  rw [← show cost r = runSlice G r from if_pos hr]
  exact steps hn

#print axioms dispatch_slice
#print axioms slice_seed
#print axioms run_slice
#print axioms slice_add
#print axioms slice_time
#print axioms slice_power
#print axioms slice_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
