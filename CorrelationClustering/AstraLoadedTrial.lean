import CorrelationClustering.AstraLoadedPacket
import CorrelationClustering.AstraBlockSlot

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V]

def loadedTrial (xs : List V) (r B : ℕ) (rs : List (Row V)) (cs : List (Col V))
    (hc : cs = columns xs r) : Attempt V :=
  let out := loadedPacket xs r rs (recoveredKeys xs r cs hc) (recoveredKeys_eq cs hc)
  let t := loadedTable cs out.1
  let z := t.1.paidVerify out.2.1 rs
  (if z.1 then some (B,t.1.rat) else none,out.2.2+(t.2+z.2))

theorem loadedTrial_spec (xs : List V) (pos neg : V → Finset V) (r B : ℕ)
    (rs : List (Row V)) (cs : List (Col V)) (hc : cs = columns xs r)
    (hr : rs = rows xs pos neg B r) :
    let a := loadedTrial xs r B rs cs hc
    let b := measuredTrial xs pos neg r B
    a.1 = b.1 ∧ a.2 ≤ b.2 := by
  subst rs cs
  let p := (packedIndex xs r (rows xs pos neg B r)).1
  obtain ⟨eq,le⟩ := loadedTable_spec p
  unfold p at eq le
  simp only [loadedTrial,measuredTrial,loadedPacket_eq,(generate_spec xs pos neg B r).1,eq]
  exact ⟨trivial,Nat.add_le_add_left (Nat.add_le_add_right (le.trans (Nat.le_add_left _ _)) _) _⟩

variable {n : ℕ}

def aligned (db : List (Bits.Read.Block n)) (r : ℕ) :=
  ∀ B ≤ n, (slot db B).1.2 = columns (List.finRange n) r

theorem reload_aligned (G : SignedGraph (Fin n)) (r : ℕ) : aligned (reload G r).1 r :=
  fun B hb => congrArg Prod.snd (slot_spec G r B hb).1

def readTrial [DecidableEq (Fin n)] (db : List (Bits.Read.Block n)) (r : ℕ)
    (h : aligned db r) (B : ℕ) (hb : B ≤ n) : Attempt (Fin n) :=
  let t := slot db B
  let a := loadedTrial (List.finRange n) r B t.1.1 t.1.2 (h B hb)
  (a.1,a.2+t.2)

theorem readTrial_spec (G : SignedGraph (Fin n)) (r B : ℕ) (hb : B ≤ n) :
    let a := readTrial (reload G r).1 r (reload_aligned G r) B hb
    let b := measuredTrial (List.finRange n) G.pos G.neg r B
    a.1 = b.1 ∧ a.2 ≤ b.2+slotFee n := by
  obtain ⟨eq,le⟩ := slot_spec G r B hb
  obtain ⟨same,cap⟩ := loadedTrial_spec (List.finRange n) G.pos G.neg r B _ _
    (reload_aligned G r B hb) (congrArg Prod.fst eq)
  exact ⟨same,Nat.add_le_add cap le⟩

#print axioms loadedTrial_spec
#print axioms readTrial_spec
end CorrelationClustering.Astra.Exec
