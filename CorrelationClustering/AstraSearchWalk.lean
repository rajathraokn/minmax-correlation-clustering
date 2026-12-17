import CorrelationClustering.AstraReadBlocks
import CorrelationClustering.AstraBlockSlot
import CorrelationClustering.AstraPaidVerify
import CorrelationClustering.AstraRootOffer
import CorrelationClustering.AstraReload
import CorrelationClustering.AstraRootSearch

/- Claude Code, proposal j. Counts are for modeled events. -/

namespace CorrelationClustering.Astra.Exec.Bits.Read

/-- Frames of blocks along its own recursion: one at the end (the emptiness test), one when a
read fails, and two per block read (the recursive call and the cons under Option.map). The
block reader index charges its own work. -/
def blocksWalk (n k : ℕ) : ℕ → Tape → ℕ
  | 0, _ => 1
  | j+1, s =>
    match (index n k s).1 with
    | none => 1
    | some (_,t) => blocksWalk n k j t + 2

theorem blocksWalk_le (n k j : ℕ) (s : Tape) :
    blocksWalk n k j s ≤ (blocks n k j s).2 ∧ blocksWalk n k j s ≤ 2*j+1 := by
  induction j generalizing s with
  | zero => simp [blocksWalk,blocks]
  | succ j ih =>
    simp only [blocksWalk,blocks]
    generalize index n k s = a
    rcases a with ⟨_ | ⟨z,t⟩,c⟩
    · dsimp only
      omega
    · have := ih t
      dsimp only
      omega

#print axioms blocksWalk_le
end CorrelationClustering.Astra.Exec.Bits.Read

namespace CorrelationClustering.Astra.Exec
open Bits
variable {α : Type*}

/-- The calls lookupLoop executes: per visited block one emptyFuel test (compareLE recurses w
times, w+1 calls), and unless the fuel is empty one subBits (w+1 calls) and its own frame; one
frame at the end of the list. -/
def lookupWalk (w : ℕ) : ℕ → List α → ℕ
  | _, [] => 1
  | j, _::xs =>
    if emptyFuel w j then (w+1)+1 else (w+1)+(w+1)+1 + lookupWalk w (subBits w j 1 0) xs

/-- lookupLoop's charge is exactly the calls it executes. -/
theorem lookupWalk_eq (w : ℕ) (fallback : α) (j : ℕ) (xs : List α) :
    lookupWalk w j xs = (lookupLoop w fallback j xs).2 := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [lookupWalk,lookupLoop]
    split_ifs
    · rfl
    · dsimp only
      rw [ih]
      omega

#print axioms lookupWalk_eq
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec
open LP Bits
variable {V : Type*} [DecidableEq V]

/-- paidVerify charges at least its lane width for every row it checks. -/
theorem paidVerify_rows (p : Prepared V) (k : ℕ) (rs : List (Row V)) :
    rs.length * k ≤ (p.paidVerify k rs).2 := by
  induction rs with
  | nil => simp [Prepared.paidVerify]
  | cons row rs ih =>
    simp only [Prepared.paidVerify,List.length_cons,Nat.succ_mul]
    omega

#print axioms paidVerify_rows
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec.Mix
open LP
variable {n : ℕ} [DecidableEq (Fin n)]

/-- offer's charge covers its column table (2|cs|+1) and at least one unit per row it checks. -/
theorem offer_charge (r B : ℕ) (rs : List (Row (Fin n))) (cs : List (Col (Fin n)))
    (hc : cs = columns (List.finRange n) r) :
    2*cs.length+1 + rs.length ≤ (offer r B rs cs hc).2 := by
  have lane : (seedPacket (List.finRange n) r rs (recoveredKeys (List.finRange n) r cs hc)
      (recoveredKeys_eq cs hc)).2.1 = laneBits n r := by
    simp only [seedPacket,Bits.laneCode_eq,List.length_finRange]
  have pv := paidVerify_rows (loadedTable cs (seedPacket (List.finRange n) r rs
    (recoveredKeys (List.finRange n) r cs hc) (recoveredKeys_eq cs hc)).1).1
    (seedPacket (List.finRange n) r rs (recoveredKeys (List.finRange n) r cs hc)
      (recoveredKeys_eq cs hc)).2.1 rs
  rw [lane] at pv
  have l4 : 1 ≤ laneBits n r := by
    unfold laneBits
    have : 4 ≤ (n+4)*(n+1) := by nlinarith
    omega
  have m : rs.length ≤ rs.length * laneBits n r := Nat.le_mul_of_pos_right _ l4
  have lt : (loadedTable cs (seedPacket (List.finRange n) r rs
      (recoveredKeys (List.finRange n) r cs hc) (recoveredKeys_eq cs hc)).1).2 = 2*cs.length+1 := rfl
  simp only [offer]
  rw [lane] at *
  omega

#print axioms offer_charge
end CorrelationClustering.Astra.Exec.Mix

namespace CorrelationClustering.Astra.Exec
open Bits
variable {n : ℕ}

/-- Steps of reload outside the passes that charge for themselves: the block reader's frames,
the length walk of the fetched tape, and the closing frames (getD, pair, sum). -/
def reloadWalk (G : SignedGraph (Fin n)) (r : ℕ) : ℕ :=
  let a := History.fetch (serve G r).1
  Read.blocksWalk n a.1.length (n+1) a.1 + (a.1.length+1) + 3

theorem reloadWalk_le (G : SignedGraph (Fin n)) (r : ℕ) :
    reloadWalk G r ≤ (reload G r).2 + 3 ∧ reloadWalk G r ≤ (n+524288)^(2304*r+11550) + 3 := by
  have b := (Read.blocksWalk_le n (History.fetch (serve G r).1).1.length (n+1)
    (History.fetch (serve G r).1).1).1
  have w : reloadWalk G r ≤ (reload G r).2 + 3 := by
    unfold reloadWalk reload
    dsimp only
    omega
  exact ⟨w,w.trans (Nat.add_le_add_right (reload_spec G r).2 3)⟩

#print axioms reloadWalk_le
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec.Mix
open LP
variable {n : ℕ} [DecidableEq (Fin n)]

/-- Steps of one tryBudget outside the passes that charge for themselves: the slot's lookup walk
and its size, recovering the column keys (attach and map over the slot's columns), listing the
row ids (attach and map over its rows), clipping the solution over the keys, and frames. -/
def trialWalk (db : List (Bits.Read.Block n)) (B : ℕ) : ℕ :=
  let t := slot db B
  lookupWalk B.size B db + B.size + (2*t.1.2.length+2) + (2*t.1.1.length+2) +
    (t.1.2.length+1) + 8

/-- Steps of searchDB along its own recursion: two frames per level, and a trial exactly at the
levels where searchDB runs one. -/
def searchWalk (db : List (Bits.Read.Block n)) (r : ℕ) (h : aligned db r) :
    (k : ℕ) → k ≤ n → ℕ
  | 0, _ => trialWalk db 0 + 2
  | k+1, hk =>
    let a := searchDB db r h k (Nat.le_of_succ_le hk)
    searchWalk db r h k (Nat.le_of_succ_le hk) +
      (match a.1 with
       | some _ => 2
       | none => trialWalk db (k+1) + 2)

theorem searchWalk_le (db : List (Bits.Read.Block n)) (r : ℕ) (h : aligned db r) (k : ℕ)
    (hk : k ≤ n) : searchWalk db r h k hk ≤ 3*(searchDB db r h k hk).2 := by
  have trial : ∀ (B : ℕ) (hb : B ≤ n),
      trialWalk db B + 2 ≤ 3*((tryBudget db r h B hb).2 + (4*n+8)) := by
    intro B hb
    have oc := offer_charge r B (slot db B).1.1 (slot db B).1.2 (h B hb)
    have lw := lookupWalk_eq B.size (([],[]) : Bits.Read.Block n) B db
    have sl : (slot db B).2 = (lookupLoop B.size (([],[]) : Bits.Read.Block n) B db).2 + B.size := rfl
    unfold trialWalk tryBudget
    dsimp only
    omega
  induction k with
  | zero =>
    have t := trial 0 hk
    simp only [searchWalk,searchDB]
    omega
  | succ k ih =>
    have e := ih (Nat.le_of_succ_le hk)
    have t := trial (k+1) hk
    simp only [searchWalk,searchDB]
    generalize searchDB db r h k (Nat.le_of_succ_le hk) = a at e ⊢
    rcases a with ⟨_ | b,c⟩
    · simp only [] at e ⊢
      exact (Nat.add_le_add e t).trans (by omega)
    · simp only [] at e ⊢
      omega

#print axioms searchWalk_le
end CorrelationClustering.Astra.Exec.Mix

namespace CorrelationClustering.Astra.Exec.Mix
open LP
variable {n : ℕ} [DecidableEq (Fin n)]

/-- A concrete traversal bound for searchDB on any aligned database: at most k+1 levels, each
slot lookup walks at most B+1 blocks, the columns are the aligned ones, and R bounds the rows of
the slots it can reach. aligned fixes only the columns, so the row bound is a hypothesis. -/
theorem searchWalk_steps (db : List (Bits.Read.Block n)) (r : ℕ) (h : aligned db r) (k K R : ℕ)
    (hk : k ≤ n) (hK : k ≤ K) (hR : ∀ B ≤ k, (slot db B).1.1.length ≤ R) :
    searchWalk db r h k hk ≤ (k+1)*((K+1)*(2*K.size+3) + K.size +
      3*(columns (List.finRange n) r).length + 2*R + 15) := by
  have trial : ∀ B, B ≤ k → B ≤ n → trialWalk db B + 2 ≤ (K+1)*(2*K.size+3) + K.size +
      3*(columns (List.finRange n) r).length + 2*R + 15 := by
    intro B hB hb
    have lw := lookupWalk_eq B.size (([],[]) : Bits.Read.Block n) B db
    have ls := (lookupLoop_spec B.size (([],[]) : Bits.Read.Block n) B db (Nat.lt_size_self B)).2
    have sz : B.size ≤ K.size := Nat.size_le_size (by omega)
    have m : (B+1)*(2*B.size+3) ≤ (K+1)*(2*K.size+3) := Nat.mul_le_mul (by omega) (by omega)
    have c := h B hb
    have rr := hR B hB
    unfold trialWalk
    dsimp only
    rw [c]
    omega
  induction k with
  | zero =>
    have t := trial 0 le_rfl hk
    simp only [searchWalk]
    omega
  | succ k ih =>
    have e := ih (Nat.le_of_succ_le hk) (by omega) (fun B hB => hR B (by omega))
      (fun B hB hb => trial B (by omega) hb)
    have t := trial (k+1) le_rfl hk
    simp only [searchWalk]
    generalize (searchDB db r h k (Nat.le_of_succ_le hk)).1 = a
    have ex : (k+1+1)*((K+1)*(2*K.size+3) + K.size + 3*(columns (List.finRange n) r).length +
        2*R + 15) = (k+1)*((K+1)*(2*K.size+3) + K.size + 3*(columns (List.finRange n) r).length +
        2*R + 15) + ((K+1)*(2*K.size+3) + K.size + 3*(columns (List.finRange n) r).length +
        2*R + 15) := by ring
    rw [ex]
    rcases a with _ | b
    · dsimp only
      exact Nat.add_le_add e t
    · dsimp only
      exact Nat.add_le_add e (by omega)

#print axioms searchWalk_steps
end CorrelationClustering.Astra.Exec.Mix
