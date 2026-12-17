import CorrelationClustering.AstraDeviceGreedyFeed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ChoicePC where
  | read (seen many : Bool) | bit (seen many : Bool) | done (many : Bool)
  deriving Fintype

/-- Only two bits of control are needed for the test in retainBranch. -/
def chooseBranch : Table ChoicePC
  | .read s m, (_,some true,_,_) => some (.bit s m,.stay,.pop,.stay,.stay)
  | .bit s m, (_,some b,_,_) => some (.read (s || b) (m || (s && b)),.push b,.pop,.stay,.stay)
  | .read _ m, _ => some (.done m,.stay,.pop,.stay,.stay)
  | _, _ => none

variable {α : Type}

theorem branch_many (p : α → Bool) (cs : List α) (k : ℕ) (a t z v : Tape) :
    Stops chooseBranch (.read (decide (0 < k)) (decide (1 < k)),a,protect (cs.map p) t,z,v)
      (.done (decide (1 < k+(cs.filter p).length)),(cs.map p).reverse ++ a,t,z,v)
      (2*cs.length+1) := by
  induction cs generalizing k a with
  | nil => simp only [List.filter_nil,List.length_nil,add_zero]; exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    let j := k + if p c then 1 else 0
    have e : k+((c::cs).filter p).length = j+(cs.filter p).length := by
      cases h : p c <;> simp [j,h]; omega
    have start : drive chooseBranch 2
        (.read (decide (0 < k)) (decide (1 < k)),a,protect ((c::cs).map p) t,z,v) =
        some (.read (decide (0 < j)) (decide (1 < j)),p c::a,protect (cs.map p) t,z,v) := by
      have one : decide (0 < j) = (decide (0 < k) || p c) := by
        cases h : p c <;> simp [j,h]
      have two : decide (1 < j) = (decide (1 < k) || (decide (0 < k) && p c)) := by
        rw [Bool.eq_iff_iff]
        cases h : p c <;> simp [j,h]; omega
      rw [one,two]
      rfl
    rw [List.length_cons,show 2*(cs.length+1)+1 = 2+(2*cs.length+1) by omega,e]
    refine stops_after start ?_
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih j _

#print axioms branch_many
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem branch_mask (Q : Finset (Fin n)) (t z v : Tape) :
    Stops chooseBranch (.read false false,[],protect (packedMask Q) t,z,v)
      (.done (decide (1 < Q.card)),(packedMask Q).reverse,t,z,v) (2*n+1) := by
  have h := branch_many (maskBit Q) (List.finRange n) 0 [] t z v
  have eq : maskBit Q = fun c => decide (c ∈ Q) := by
    funext c
    rw [Bool.eq_iff_iff,maskBit_iff,decide_eq_true_eq]
  have len : ((List.finRange n).filter (maskBit Q)).length = Q.card := by
    rw [eq,← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext i
    simp
  rw [zero_add,len,List.append_nil,List.length_finRange] at h
  exact h

#print axioms branch_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (H : Finset (Fin n))

def packBranch := seqTable runPack chooseBranch (fun _ => ChoicePC.read false false)
def branchTime (n : ℕ) := 8*n+3+1+greedyTime n+1+(2*n+1)

theorem pack_branch (U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (t z v : Tape) :
    let cs := List.finRange n
    let Q := (indexedPack cs get u (enumerate cs H)).1.1
    let w := splitFlags U f b ++ z
    Stops packBranch (.inl (.inl .start),[],t,w,packedMask H ++ (triangleTape get u cs ++ v))
      (.inr (.done (decide (1 < Q.card))),(packedMask Q).reverse,t,protect (packedMask H) w,v)
      (branchTime n) := by
  intro cs Q w
  exact seq_stops (q := chooseBranch) (fun _ => ChoicePC.read false false)
    (greedy_pack get u H U f b t z v) (branch_mask Q t _ v)

#print axioms pack_branch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
