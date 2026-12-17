import CorrelationClustering.AstraDeviceSpoolLoop
import CorrelationClustering.AstraDeviceRepeat

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def commonPool : RetainTable n → Tape
  | [] => []
  | (P,a)::tab => true :: protect (packedMask P) (protect (childData a.1) (commonPool tab))

theorem common_pool (tab : RetainTable n) (c : Fin n) :
    childPool c tab = commonPool tab ++ (false::protect (false::wordBits (some c)) []) := by
  induction tab with
  | nil => simp [childPool,commonPool,selectedRows,rowInput,framed]
  | cons p tab ih =>
    obtain ⟨P,a⟩ := p
    simp only [childPool,commonPool,ih,protect,List.cons_append,List.append_assoc]

#print axioms common_pool
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sharedRows (p : GridPass n) (tab : RetainTable n) :=
  protect (rowInput id none p.1.val.rows []) (commonPool tab)

theorem shared_rows (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) :
    feedArgs p U tab c =
      (packedMask p.2,sharedRows p tab ++ (false::protect (false::wordBits (some c)) []),
        wordBits (some c),packedMask U) := by
  simp only [feedArgs,recordInput,sharedRows,common_pool,protect,List.append_assoc]

#print axioms shared_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem shared_length (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (len : tab.length ≤ n) (c : Fin n) : (sharedRows p tab).length ≤ 16*(n+2)^3 := by
  have b := feed_size p U tab len c
  rw [shared_rows] at b
  simp only [List.length_append] at b
  omega

#print axioms shared_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem shared_list (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (cs : List (Fin n)) (a z u : Tape) :
    gatherFeed (feedArgs p U tab) (fun c => decide (c ∈ p.2)) cs a z u =
      (repeatedMask true (packedMask p.2) cs.length a,[false],
       spoolList p.2 (sharedRows p tab) cs z,repeatedMask false (packedMask U) cs.length u) := by
  induction cs generalizing a z u with
  | nil => rfl
  | cons c cs ih =>
    rw [gatherFeed]
    rw [ih,shared_rows]
    rfl

#print axioms shared_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem shared_stage (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) :
    stageFeed p U c tab =
      (passCopies n (packedMask p.2),[false],spoolOut p.2 c (sharedRows p tab),
        repeatedMask false (packedMask U) n (protect (packedMask U) [])) := by
  unfold stageFeed activeFeed
  dsimp only
  simp only [shared_list,List.length_finRange,shared_rows]
  rfl

#print axioms shared_stage
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
