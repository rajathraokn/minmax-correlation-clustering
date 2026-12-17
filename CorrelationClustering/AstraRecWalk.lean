import CorrelationClustering.AstraGridWalk
import CorrelationClustering.AstraRunControl

/- Claude Code, proposal i. Counts are for modeled events. -/

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

/-- Control of indexedExecute along its own recursion, with every layer's local control read off
that layer's indexed outputs: reading the matrix table and the words, the indexed layer's
control, the control of each distinct child, and, when the branch runs, the next level's
control on the prepared query. -/
def indexedExecuteControl (xs : List (Fin n)) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → ℕ
  | 0, _, _, _, _ => 1
  | r+1, S, K, Z, w =>
    let p := scaleWord k Z
    let m := (count K Z).1
    let tab := meterMatrix xs w
    let d := fun i j => (tab.1 i j).1
    let u := thresholdWord B Z r
    let child := fun P => indexedExecute xs B k r P p.1.2.1 p.1.2.1 w
    let h := layerHeavy xs tab.1 S m p.1.1 p.1.2.1 k u.1 child
    let l := (enumerate xs h.2).toFinset.card
    let a := Mix.prepare xs w d (layerTree xs tab.1 h.2) l
    (5*(xs.length*xs.length+1) + 24) +
      indexedLayerControl xs tab.1 S m p.1.1 p.1.2.1 k u.1 child +
      ((layerSets xs tab.1 S m p.1.1 p.1.2.1 k u.1).map
        (fun P => indexedExecuteControl xs B k r P p.1.2.1 p.1.2.1 w)).sum +
      (if 1 < h.2.card then indexedExecuteControl xs B k r h.1 l p.1.2.2 a.1 else 0)

theorem indexedExecuteControl_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (B k s : ℕ)
    (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    indexedExecuteControl xs B k s S K Z w ≤ (indexedExecute xs B k s S K Z w).2^2 := by
  induction s generalizing S K Z w with
  | zero => simp [indexedExecuteControl,indexedExecute]
  | succ r ih =>
    obtain ⟨hroom,-⟩ := measuredRoom_spec all w (count K Z).1 k Z
    obtain ⟨hn,-,-,-,-,-⟩ := room_bounds xs (readMatrix xs w).1 (count K Z).1 k Z
    dsimp only [indexedExecuteControl,indexedExecute]
    apply layer_square
    · intro g c
      have lc := indexedLayerControl_fee all (meterMatrix xs w).1 (readMatrix xs w).1 S
        (count K Z).1 (scaleWord k Z).1.1 (scaleWord k Z).1.2.1 k (thresholdWord B Z r).1 Z g
        (fun P => indexedExecute xs B k r P (scaleWord k Z).1.2.1 (scaleWord k Z).1.2.1 w)
      rw [hroom]
      generalize room xs (readMatrix xs w).1 (count K Z).1 k Z = H at hn lc ⊢
      have r6 : H ≤ reserve xs.length g H := by
        unfold reserve
        have := Nat.le_self_pow (by norm_num : 6 ≠ 0) H
        omega
      generalize reserve xs.length g H = R at lc r6 ⊢
      have big : R + (xs.length*xs.length+1) ≤ 1 + xs.length*xs.length + (count K Z).1 +
          k*(2*k) + g + (thresholdWord B Z r).2 + (scaleWord k Z).2 + c + R +
          (meterMatrix xs w).2 := by omega
      have sq := Nat.pow_le_pow_left big 2
      have e : (R + (xs.length*xs.length+1))^2 =
          R^2 + 2*R*(xs.length*xs.length+1) + (xs.length*xs.length+1)^2 := by ring
      have m : 32*(xs.length*xs.length+1) ≤ 2*R*(xs.length*xs.length+1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · intro P
      exact ih P _ _ _
    · exact (ih _ _ _ _).trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2)

#print axioms indexedExecuteControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix

/-- Control of indexedFinish with the indexed execute control: the start word and the executed
recursion. -/
def indexedFinishControl {n : ℕ} (xs : List (Fin n)) (B r : ℕ) (read : Query (Fin n)) : ℕ :=
  let p := startWord xs.length r
  indexedExecuteControl xs B p.1.1 r xs.toFinset 1 p.1.2 read + 4

/-- Control of indexedDispatch, following the same search result and branches. The search and
the reload themselves are left at frame cost here. -/
def indexedDispatchControl {n : ℕ} [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : ℕ :=
  let z := searchDB db r h n le_rfl
  match z.1 with
  | none => 2
  | some a =>
    if n = 0 then 2
    else
      let xs := List.finRange n
      (if a.B = 0 then zeroControl n else indexedFinishControl xs a.B r a.read) + 4

/-- Control of indexedRun: reload, dispatch and the final product. -/
def indexedRunControl {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : ℕ :=
  let db := reload G r
  @indexedDispatchControl n (binaryEq n) db.1 r (reload_aligned G r) + 4

theorem indexedRunControl_le {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    indexedRunControl G r ≤ (indexedRun G r).2^2 + zeroControl n + 12 := by
  have fin : ∀ (B : ℕ) (rd : Query (Fin n)), indexedFinishControl (List.finRange n) B r rd ≤
      (indexedFinish (List.finRange n) B r rd).2^2 + 4 := by
    intro B rd
    unfold indexedFinishControl indexedFinish
    dsimp only
    have e := indexedExecuteControl_le (List.mem_finRange) B
      (startWord (List.finRange n).length r).1.1 r
      (List.finRange n).toFinset 1 (startWord (List.finRange n).length r).1.2 rd
    have g := Nat.pow_le_pow_left (Nat.le_add_right (indexedExecute (List.finRange n) B
      (startWord (List.finRange n).length r).1.1 r (List.finRange n).toFinset 1
      (startWord (List.finRange n).length r).1.2 rd).2 (startWord (List.finRange n).length r).2) 2
    omega
  have disp : ∀ (inst : DecidableEq (Fin n)) (db : List (Read.Block n)) (h : aligned db r),
      @indexedDispatchControl n inst db r h ≤
        (@indexedDispatch n inst db r h).2^2 + zeroControl n + 8 := by
    intro inst db h
    unfold indexedDispatchControl indexedDispatch
    generalize searchDB db r h n le_rfl = z
    rcases z with ⟨_ | a,c⟩
    · dsimp only
      omega
    · dsimp only
      split_ifs with h0 hB
      · omega
      · omega
      · have e := fin a.B a.read
        have g := Nat.pow_le_pow_left
          (Nat.le_add_left (indexedFinish (List.finRange n) a.B r a.read).2 c) 2
        dsimp only
        omega
  have d := disp (binaryEq n) (reload G r).1 (reload_aligned G r)
  unfold indexedRunControl indexedRun
  dsimp only
  have v : 1 ≤ vertexFee n + 2*n.size := by unfold vertexFee; omega
  have w : (@indexedDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).2 ≤
      ((@indexedDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).2 +
        (reload G r).2) * (vertexFee n + 2*n.size) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ v)
  have g := Nat.pow_le_pow_left w 2
  omega

#print axioms indexedRunControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial
