import CorrelationClustering.AstraDeviceRowBill

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

abbrev RowMachine := Sum (Sum RowPackPC FanPC) (Gather PreparedPC)
def buildRow : Table RowMachine :=
  seqTable assembleRow preparedCodes (fun _ => Sum.inr GatherPC.next)
def buildGrid : Table (Gather RowMachine) := gather buildRow (.inl (.inl .start))

def RowGrid (s : Fin n → Four Tape) (v : Fin n → List (Mark (Fin n))) (i : ℕ) :=
  Stops buildGrid (.inr .next,gridFeed s) (.inr .next,[],gridTape v,[],[]) i

theorem row_table (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (v : Fin n → List (Mark (Fin n))) (i : Fin n → ℕ)
    (h : ∀ c, PrepWritten (compactRow ps U tab c) (v c) (i c)) :
    RowGrid (rowArgs ps U tab) v
      (∑ c, gatherCost (rowArgs ps U tab c) (rowCost ps tab c+1+i c) [] (codeTape (v c))) := by
  let s := rowArgs ps U tab
  have one (c : Fin n) : Stops buildRow (.inl (.inl .start),s c)
      (.inr (.inr .next),[],codeTape (v c),[],[]) (rowCost ps tab c+1+i c) :=
    seq_stops (q := preparedCodes) (fun _ => Sum.inr GatherPC.next) (row_args ps U tab c) (h c)
  have g := gather_list buildRow (.inl (.inl .start)) s (fun _ => true) (fun _ => [])
    (fun c => codeTape (v c)) (.inr (.inr .next)) (fun c => rowCost ps tab c+1+i c) one
    (List.finRange n) [] [] []
  have all : (List.finRange n).toFinset = Finset.univ := by ext; simp
  simp only [List.filter_true,List.nil_append,← List.sum_toFinset _ (List.nodup_finRange n),all] at g
  have eq (cs : List (Fin n)) :
      framed id (cs.map fun c => codeTape (v c)) = framed codeTape (cs.map v) := by
    induction cs with
    | nil => rfl
    | cons c cs ih => exact congrArg (fun t => true :: (codeTape (v c) ++ t)) ih
  rw [eq] at g
  exact ⟨g,rfl⟩

#print axioms row_table
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem row_charge (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (c : Fin n) (len : tab.length ≤ n) (pos : 0 < ps.length) (i : ℕ) :
    gatherCost (rowArgs ps U tab c) (rowCost ps tab c+1+i) []
      (codeTape ((retainCodes (List.nodup_finRange n) U ps tab).1 c)) ≤
      ps.length * (6*(126*(n+2)^3)) + 5*i := by
  have extra := row_bill ps U tab c len pos
  have b := grid_item ps U tab pos c i
  unfold gatherCost at b ⊢
  nlinarith [Nat.zero_le (rowFeed ps U tab c).2.1.length]

#print axioms row_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem row_write (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (len : tab.length ≤ n) (pos : 0 < ps.length) (i : Fin n → ℕ)
    (h : ∀ c, PrepWritten (compactRow ps U tab c) ((retainCodes (List.nodup_finRange n) U ps tab).1 c) (i c)) :
    ∃ k ≤ 6*(passBudget n * ps.length) + 5*(∑ c, i c),
      RowGrid (rowArgs ps U tab) (retainCodes (List.nodup_finRange n) U ps tab).1 k := by
  let v := (retainCodes (List.nodup_finRange n) U ps tab).1
  let b := fun c => gatherCost (rowArgs ps U tab c) (rowCost ps tab c+1+i c) [] (codeTape (v c))
  refine ⟨_,?_,row_table ps U tab v i h⟩
  apply (pass_sum i b (ps.length*(6*(126*(n+2)^3))) 0 (fun c => by
    simpa only [zero_mul,add_zero] using row_charge ps U tab c len pos (i c))).trans
  exact le_of_eq (by unfold passBudget; ring)

#print axioms row_write
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
