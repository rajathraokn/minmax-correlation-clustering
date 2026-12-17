import CorrelationClustering.AstraDevicePrepare

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

abbrev PreparedPC := Sum PrepPC SealedPC
def prepCell : Table PreparedPC := seqTable stagePrep sealedCell (fun _ => sealedStart)
def prepCellStart : PreparedPC := .inl prepStart

def cellTime (p : GridPass n) (tab : RetainTable n) (i : ℕ) :=
  prepCost n (labelWidth n) (sharedRows p tab).length+1+i

theorem prepare_cell {p : GridPass n} {U : Finset (Fin n)} {c : Fin n} {tab : RetainTable n}
    {i : ℕ} (h : SealedTrace p U c tab i) :
    Stops prepCell (prepCellStart,prepArgs p U c tab)
      (.inr (.inr .done),sealBits (retainedMark p U tab c),[],[],[]) (cellTime p tab i) := by
  exact seq_stops (q := sealedCell) (fun _ => sealedStart) (prepare_stage p U c tab) h

#print axioms prepare_cell
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def preparedCodes : Table (Gather PreparedPC) := gather prepCell prepCellStart

def PrepWritten (s : Four Tape) (vs : List (Mark (Fin n))) (i : ℕ) :=
  Stops preparedCodes (.inr .next,s) (.inr .next,[],codeTape vs,[],[]) i

theorem prep_output {α : Type} (s : α → Four Tape) (cs : List α)
    (v : α → Mark (Fin n)) (i : α → ℕ)
    (h : ∀ c ∈ cs, Stops prepCell (prepCellStart,s c) (.inr (.inr .done),sealBits (v c),[],[],[]) (i c)) :
    PrepWritten (codeFeed s cs) (cs.map v)
      (cs.map fun c => gatherCost (s c) (i c) (sealBits (v c)) []).sum := by
  have g := gather_list prepCell prepCellStart (fun c : {x // x ∈ cs} => s c.val)
    (fun _ => true) (fun c => sealBits (v c.val)) (fun _ => []) (.inr (.inr .done))
    (fun c => i c.val) (fun c => h c.val c.property) cs.attach [] [] []
  have eq {β : Type} (f : α → β) :
      (cs.attach.map fun c => f c.val) = cs.map f := by
    have map := congrArg (List.map f) (List.attach_map_subtype_val cs)
    rw [List.map_map] at map
    exact map
  have e := eq (fun c => gatherCost (s c) (i c) (sealBits (v c)) [])
  have f := eq (fun c => sealBits (v c))
  simp only [List.filter_true,List.append_nil,e,f] at g
  refine ⟨?_,rfl⟩
  simp only [codeTape,List.map_map,Function.comp_def]
  exact g

#print axioms prep_output
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def compactRow (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) :=
  codeFeed (fun p => prepArgs p U c tab) ps

def prepTime (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) (i : ℕ) :=
  gatherCost (prepArgs p U c tab) (cellTime p tab i) (sealBits (retainedMark p U tab c)) []

theorem prep_row (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (c : Fin n) (i : GridPass n → ℕ) (h : ∀ p ∈ ps, SealedTrace p U c tab (i p)) :
    PrepWritten (compactRow ps U tab c) ((retainCodes (List.nodup_finRange n) U ps tab).1 c)
      (ps.map fun p => prepTime p U tab c (i p)).sum := by
  have g := prep_output (fun p => prepArgs p U c tab) ps
    (fun p => retainedMark p U tab c) (fun p => cellTime p tab (i p)) (fun p hp => prepare_cell (h p hp))
  simp only [retainCodes,(retainRow_spec _ _).1,List.map_map]
  exact g

#print axioms prep_row
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem prep_charge (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (len : tab.length ≤ n) (c : Fin n) (i : ℕ) :
    prepTime p U tab c i ≤ sealTime p U tab c i + 11*passBudget n := by
  have hn := Nat.zero_lt_of_lt c.isLt
  have work := prepare_cap hn (show labelWidth n ≤ n+1 from Nat.size_le.mpr Nat.lt_two_pow_self)
    (shared_length p U tab len c)
  have size := prepare_size p U c tab len
  dsimp only [tapeSize] at size
  have lower : 126*(n+2)^3 ≤ passBudget n := by
    have := Nat.le_mul_of_pos_left (126*(n+2)^3) hn
    unfold passBudget
    exact this.trans (le_of_eq (by ring))
  have pos : 0 < (n+2)^3 := by positivity
  unfold prepTime sealTime gatherCost cellTime
  omega

#print axioms prep_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
