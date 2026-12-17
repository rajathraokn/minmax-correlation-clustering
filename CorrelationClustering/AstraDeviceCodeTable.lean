import CorrelationClustering.AstraDeviceCodeRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

abbrev MatrixPC := Gather (Gather SealedPC)
def writeGrid : Table MatrixPC := gather writeCodes (.inr .next)

def gridFeed (s : Fin n → Four Tape) :=
  gatherFeed s (fun _ => true) (List.finRange n) [] [] []

def gridTape (v : Fin n → List (Mark (Fin n))) := framed codeTape ((List.finRange n).map v)

def GridWritten (s : Fin n → Four Tape) (v : Fin n → List (Mark (Fin n))) (i : ℕ) :=
  Stops writeGrid (.inr .next,gridFeed s) (.inr .next,[],gridTape v,[],[]) i

/-- One start and one halt for the full list of vertex codes. -/
theorem code_table (s : Fin n → Four Tape) (v : Fin n → List (Mark (Fin n)))
    (i : Fin n → ℕ) (h : ∀ c, Written (s c) (v c) (i c)) :
    GridWritten s v (∑ c, gatherCost (s c) (i c) [] (codeTape (v c))) := by
  have g := gather_list writeCodes (.inr .next) s (fun _ => true) (fun _ => [])
    (fun c => codeTape (v c)) (.inr .next) i h (List.finRange n) [] [] []
  have all : (List.finRange n).toFinset = Finset.univ := by ext; simp
  simp only [List.filter_true,List.nil_append,← List.sum_toFinset _ (List.nodup_finRange n),all] at g
  have eq (cs : List (Fin n)) :
      framed id (cs.map fun c => codeTape (v c)) = framed codeTape (cs.map v) := by
    induction cs with
    | nil => rfl
    | cons c cs ih => exact congrArg (fun t => true :: (codeTape (v c) ++ t)) ih
  rw [eq] at g
  exact ⟨g,rfl⟩

#print axioms code_table
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem grid_prefix : Prefix (@gridTape n) (fun _ => True) := by
  intro f g _ _ u v h
  obtain ⟨eq,r⟩ := framed_prefix code_prefix _ _ (fun _ _ => trivial) (fun _ _ => trivial) u v h
  refine ⟨?_,r⟩
  funext c
  exact (List.map_inj_left.mp eq) c (List.mem_finRange c)

#print axioms grid_prefix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem code_width (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (c : Fin n) :
    (codeTape ((retainCodes (List.nodup_finRange n) U ps tab).1 c)).length ≤
      ps.length * (2+2*(n+1))+1 := by
  let xs := (retainCodes (List.nodup_finRange n) U ps tab).1 c
  have count : xs.length = ps.length := by
    simp only [xs,retainCodes,(retainRow_spec _ _).1,List.length_map]
  have hw : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  apply (framed_length id (xs.map sealBits) (1+2*(n+1)) ?_).trans
  · rw [List.length_map,count]
    exact le_of_eq (by ring)
  · intro w hw'
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw'
    cases a <;> simp only [id,sealBits,markBits,List.length_append,wordBits,field_length,
      List.length_cons,List.length_nil] <;> omega

#print axioms code_width
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
