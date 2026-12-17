import CorrelationClustering.AstraDeviceCraftBill

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem close_wires {A : Type} (code : A → Option (Fin n)) (a : A)
    (xs ys : List (Fin n × A × ℕ)) :
    closeWords (xs.map (wireRow code)) (rowInput code a ys []) =
      rowInput code a (xs ++ ys) [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,closeWords,ih]
    simp only [rowInput,List.cons_append,framed,List.append_assoc]

#print axioms close_wires
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def passBlocks (ps : List (GridPass n)) : List RowBlock :=
  ps.map fun p => (packedMask p.2,p.1.val.rows.map (wireRow id))
def passTail (n : ℕ) := rowInput (n := n) id none [] []

theorem craft_passes (ps : List (GridPass n)) :
    blocksOut (passBlocks ps) (passTail n) [] = passRecords ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [passBlocks,List.map_cons,blocksOut,blockOutput]
    unfold passBlocks at ih
    rw [ih,passTail,close_wires,List.append_nil]
    rfl

#print axioms craft_passes
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def idTail (n : ℕ) :=
  if h : 0 < n then rowInput some (⟨0,h⟩ : Fin n) ((List.finRange n).map fun i => (i,i,0)) []
  else []

theorem identity_tail (s : Fitted n (Fin n)) (hn : 0 < n) (fb : s.val.fallback = id) :
    closeWords (s.val.rows.map (wireRow some)) (idTail n) = childData s := by
  rw [idTail,childData,dif_pos hn,dif_pos hn,close_wires,closedRows,fb]
  rfl

#print axioms identity_tail
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def childBlocks (tab : RetainTable n) : List RowBlock :=
  tab.map fun p => (packedMask p.1,p.2.1.val.rows.map (wireRow some))

def identityDefaults (tab : RetainTable n) :=
  ∀ p ∈ tab, p.2.1.val.fallback = id

theorem craft_children (hn : 0 < n) (tab : RetainTable n) (fb : identityDefaults tab) (a : Tape) :
    blocksOut (childBlocks tab) (idTail n) a = childRecords tab a := by
  induction tab with
  | nil => rfl
  | cons p tab ih =>
    obtain ⟨P,r⟩ := p
    have e := ih (fun q h => fb q (List.mem_cons_of_mem _ h))
    unfold childBlocks at e ⊢
    rw [List.map_cons,blocksOut,blockOutput,e,identity_tail r.1 hn (fb _ List.mem_cons_self)]
    rfl

#print axioms craft_children
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
