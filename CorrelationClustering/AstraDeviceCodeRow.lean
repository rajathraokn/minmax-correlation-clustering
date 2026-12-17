import CorrelationClustering.AstraDeviceSealCall

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def codeTape (xs : List (Mark (Fin n))) := framed id (xs.map sealBits)

theorem code_prefix : Prefix (@codeTape n) (fun _ => True) := by
  have eq (xs : List (Mark (Fin n))) : codeTape xs = framed sealBits xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (fun t => true :: (sealBits x ++ t)) ih
  intro xs ys _ _ u v h
  rw [eq,eq] at h
  exact framed_prefix seal_prefix xs ys (fun _ _ => trivial) (fun _ _ => trivial) u v h

#print axioms code_prefix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def writeCodes : Table (Gather SealedPC) := gather sealedCell sealedStart

def codeFeed {α : Type} (s : α → Four Tape) (cs : List α) :=
  gatherFeed (fun c : {x // x ∈ cs} => s c.val) (fun _ => true) cs.attach [] [] []

def Written (s : Four Tape) (vs : List (Mark (Fin n))) (i : ℕ) :=
  Stops writeCodes (.inr .next,s) (.inr .next,[],codeTape vs,[],[]) i

/-- Write a row in input order. The index can be either a centre or
a pass. Repeated indices are allowed and charged at every occurrence. -/
theorem code_output {α : Type} (s : α → Four Tape) (cs : List α)
    (v : α → Mark (Fin n)) (i : α → ℕ)
    (h : ∀ c ∈ cs, Stops sealedCell (sealedStart,s c) (.inr .done,sealBits (v c),[],[],[]) (i c)) :
    Written (codeFeed s cs) (cs.map v)
      (cs.map fun c => gatherCost (s c) (i c) (sealBits (v c)) []).sum := by
  have g := gather_list sealedCell sealedStart (fun c : {x // x ∈ cs} => s c.val)
    (fun _ => true) (fun c => sealBits (v c.val)) (fun _ => []) (.inr .done)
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

#print axioms code_output
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem mark_output (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (i : Fin n → ℕ) (h : ∀ c, SealedTrace p U c tab (i c)) :
    Written (codeFeed (fun c => stageFeed p U c tab) (List.finRange n))
      ((List.finRange n).map (retainedMark p U tab))
      (∑ c, sealTime p U tab c (i c)) := by
  have g := code_output (fun c => stageFeed p U c tab) (List.finRange n)
    (retainedMark p U tab) i (fun c _ => h c)
  have all : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange n),all] at g
  exact g

#print axioms mark_output
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def rowFeed (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) :=
  codeFeed (fun p => stageFeed p U c tab) ps

theorem code_row (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (c : Fin n) (i : GridPass n → ℕ) (h : ∀ p ∈ ps, SealedTrace p U c tab (i p)) :
    Written (rowFeed ps U tab c) ((retainCodes (List.nodup_finRange n) U ps tab).1 c)
      (ps.map fun p => sealTime p U tab c (i p)).sum := by
  have g := code_output (fun p => stageFeed p U c tab) ps
    (fun p => retainedMark p U tab c) i h
  simp only [retainCodes,(retainRow_spec _ _).1,List.map_map]
  exact g

#print axioms code_row
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
