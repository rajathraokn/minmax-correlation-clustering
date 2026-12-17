import CorrelationClustering.AstraDeviceGatherList

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def activeTime (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) (i : Fin n → ℕ) :=
  ((List.finRange n).map (activeCost p U tab i)).sum

def stageFeed (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n) :=
  let w := lastArgs (feedArgs p U tab c) []
  activeFeed p U tab w.1 w.2.2.1 w.2.2.2

/-- The extra call's row and pool tape is placed above the table just written.
No active keys are supplied by the caller. -/
theorem active_stage (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n)
    (i : Fin n → ℕ) (h : ∀ v, RecordTrace p U v tab (i v)) :
    Stops active (.inr .next,stageFeed p U c tab) (.inr .done,(markInput p U c tab).2)
      (activeTime p U tab i + (3*(feedArgs p U tab c).2.1.length+2)) := by
  let w := lastArgs (feedArgs p U tab c) []
  have first := active_list p U tab i h w.1 w.2.2.1 w.2.2.2
  have last := gather_finish recordEntry recordStart (feedArgs p U tab c)
    (markTape p.2 (entryKeys p U tab))
  exact stops_after first last

#print axioms active_stage
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def retainedMark (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) :=
  sourceValue (retainMarks (List.nodup_finRange n) U p tab).1.val c

theorem active_value (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) (c : Fin n) :
    retainedMark p U tab c =
      (retainCell (List.finRange n) p.2 (entryKeys p U tab) c).1 := by
  exact congrArg Prod.fst (fetch_map (none,0)
    (retainCell (List.finRange n) p.2 (entryKeys p U tab))
    (List.finRange n) c (List.mem_finRange c))

#print axioms active_value
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev CellPC := Sum (Sum (Guard RecordPC) GluePC) Phase
abbrev ActiveCellPC := Sum (Gather RecordPC) CellPC

local instance recordFinite : Fintype RecordPC := inferInstance

def activeCell : Table ActiveCellPC :=
  seqTable active recordCell
  (fun _ => Sum.inl (Sum.inl (Guard.start recordStart)))

def ActiveCellTrace (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    (tab : RetainTable n) (j : ℕ) :=
  let keys := entryKeys p U tab
  let v := sourceValue keys.val c
  ∃ flag, Stops activeCell (.inl (.inr .next),stageFeed p U c tab)
    (.inr (.inr (.halt flag)),markBits v,markTape p.2 keys,[],[]) j ∧
    (if flag then some v else none) = retainedMark p U tab c

theorem active_call (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n)
    (i : Fin n → ℕ) (h : ∀ v, RecordTrace p U v tab (i v))
    {j : ℕ} (g : MarkTrace p U c tab j) :
    ActiveCellTrace p U c tab
      (activeTime p U tab i + (3*(feedArgs p U tab c).2.1.length+2) + 1 + j) := by
  obtain ⟨flag,run,eq⟩ := g
  have first := active_stage p U c tab i h
  refine ⟨flag,?_,eq.trans (active_value p U tab c).symm⟩
  exact seq_stops (q := recordCell)
    (fun _ => Sum.inl (Sum.inl (Guard.start recordStart))) first run

#print axioms active_call
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
