import CorrelationClustering.AstraRecWalk
import CorrelationClustering.AstraSearchWalk

/- Claude Code, proposal j. Counts are for modeled events. -/

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix

/-- Control of indexedDispatch with the search walked: searchDB's own levels, trials and slot
lookups, then the same branches as indexedDispatchControl. -/
def auditedDispatchControl {n : ℕ} [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : ℕ :=
  let z := searchDB db r h n le_rfl
  searchWalk db r h n le_rfl +
    match z.1 with
    | none => 2
    | some a =>
      if n = 0 then 2
      else
        let xs := List.finRange n
        (if a.B = 0 then zeroControl n else indexedFinishControl xs a.B r a.read) + 4

/-- Control of indexedRun with reload and the search walked. -/
def auditedRunControl {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : ℕ :=
  let db := reload G r
  reloadWalk G r + @auditedDispatchControl n (binaryEq n) db.1 r (reload_aligned G r) + 4

theorem auditedRunControl_le {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    auditedRunControl G r ≤ 3*(indexedRun G r).2^2 + zeroControl n + 16 := by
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
      @auditedDispatchControl n inst db r h ≤
        3*(@indexedDispatch n inst db r h).2^2 + zeroControl n + 8 := by
    intro inst db h
    have sw := @searchWalk_le n inst db r h n le_rfl
    unfold auditedDispatchControl indexedDispatch
    generalize searchWalk db r h n le_rfl = W at sw ⊢
    generalize searchDB db r h n le_rfl = z at sw ⊢
    rcases z with ⟨_ | a,c⟩
    · dsimp only at sw ⊢
      have : c ≤ c^2 := Nat.le_self_pow (by norm_num) c
      omega
    · dsimp only at sw ⊢
      have cc : c ≤ c^2 := Nat.le_self_pow (by norm_num) c
      split_ifs with h0 hB
      · dsimp only
        omega
      · show W + (zeroControl n + 4) ≤
          3*(c + (Mix.zero (List.finRange n) a.read).2)^2 + zeroControl n + 8
        have e : (c + (Mix.zero (List.finRange n) a.read).2)^2 = c^2 +
            2*c*(Mix.zero (List.finRange n) a.read).2 + (Mix.zero (List.finRange n) a.read).2^2 := by
          ring
        omega
      · show W + (indexedFinishControl (List.finRange n) a.B r a.read + 4) ≤
          3*(c + (indexedFinish (List.finRange n) a.B r a.read).2)^2 + zeroControl n + 8
        have f := fin a.B a.read
        have e : (c + (indexedFinish (List.finRange n) a.B r a.read).2)^2 = c^2 +
            2*c*(indexedFinish (List.finRange n) a.B r a.read).2 +
              (indexedFinish (List.finRange n) a.B r a.read).2^2 := by
          ring
        omega
  have d := disp (binaryEq n) (reload G r).1 (reload_aligned G r)
  have rl := (reloadWalk_le G r).1
  unfold auditedRunControl indexedRun
  dsimp only
  have v : 1 ≤ vertexFee n + 2*n.size := by unfold vertexFee; omega
  have w : (@indexedDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).2 +
      (reload G r).2 ≤ ((@indexedDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).2 +
        (reload G r).2) * (vertexFee n + 2*n.size) := Nat.le_mul_of_pos_right _ v
  have g := Nat.pow_le_pow_left w 2
  have e : ((@indexedDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).2 +
      (reload G r).2)^2 = (@indexedDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).2^2 +
      2*(@indexedDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).2*(reload G r).2 +
      (reload G r).2^2 := by ring
  have rr : (reload G r).2 ≤ (reload G r).2^2 := Nat.le_self_pow (by norm_num) _
  omega

#print axioms auditedRunControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial
