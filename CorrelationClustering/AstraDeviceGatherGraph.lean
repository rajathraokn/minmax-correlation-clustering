import CorrelationClustering.AstraBoxGather
import CorrelationClustering.AstraBoxWireGraph
import CorrelationClustering.AstraDeviceGatherBound

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def gatherCap (n r : ℕ) := max (n*(4*n+4)+2) (boxScale n r+2)

theorem gather_cap (G : SignedGraph (Fin n)) (r : ℕ)
    (x : Fin (boxCols (List.finRange n) r).length → ℚ) (fee : Col (Fin n) → ℕ)
    (S : Finset (Fin n)) (m u k : ℕ) :
    let get := (meterMatrix (List.finRange n) (slotQuery r x fee)).1
    let js := gridSlots (slotAddress r) (gridCenters get S m u k)
    js.length ≤ gatherCap n r ∧ ∀ j ∈ js, j < gatherCap n r := by
  intro get js
  have cap := (UnitBox.key_graph (fun i => List.mem_finRange i) (List.nodup_finRange n)
    G.pos G.neg 0 r (Nat.zero_le _)).2.2.2.1
  have size : (boxCols (List.finRange n) r).length ≤ boxScale n r := by
    have c : (boxCols (List.finRange n) r).length ≤ boxScale (List.finRange n).length r := cap
    simpa using c
  constructor
  · have card : S.card ≤ n := by simpa using Finset.card_le_univ S
    apply le_trans _ (le_max_left _ _)
    have len : js.length = n*(4*S.card+4)+2 := (gather_grid r x fee S m u k).2
    rw [len]
    gcongr
  · intro j hj
    exact lt_of_lt_of_le (gather_bound r _ j hj)
      ((Nat.add_le_add_right size 2).trans (le_max_right _ _))

theorem gather_from_wire (G : SignedGraph (Fin n)) (r B : ℕ)
    (x : Fin (boxCols (List.finRange n) r).length → ℚ) (t : Tape)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    let get := (meterMatrix (List.finRange n) (slotQuery r x fee)).1
    let js := gridSlots (slotAddress r) (gridCenters get S m u k)
    js.length ≤ gatherCap n r ∧ (∀ j ∈ js, j < gatherCap n r) ∧
      UnitBox.gatherWire js (UnitBox.wirePair (UnitBox.pointWord B x) t) =
        UnitBox.wireRow ((gridQueries get S m u k).map Prod.fst) ++ false::t := by
  intro get js
  obtain ⟨len,addr⟩ := gather_cap G r x fee S m u k
  refine ⟨len,addr,?_⟩
  rw [UnitBox.gather_wire]
  have h : js.map (slotValue x) = (gridQueries get S m u k).map Prod.fst :=
    (gather_grid r x fee S m u k).1
  rw [← h]
  rfl

theorem gather_graph (G : SignedGraph (Fin n)) (r : ℕ) (t w : Tape)
    (run : UnitBox.WireResult (UnitBox.graphKeys (List.finRange n) G.pos G.neg r n) t w) :
    let vs := List.finRange n
    (w = UnitBox.wirePair [] t ∧ cluster G r = id) ∨
    ∃ B ≤ n, ∃ x : Fin (boxCols vs r).length → ℚ,
      w = UnitBox.wirePair (UnitBox.pointWord B x) t ∧
      roundArray vs (UnitBox.pointTable vs r x) B r = cluster G r ∧
      ∀ (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (m u k : ℕ),
      let get := (meterMatrix vs (slotQuery r x fee)).1
      let js := gridSlots (slotAddress r) (gridCenters get S m u k)
      js.length ≤ gatherCap n r ∧ (∀ j ∈ js, j < gatherCap n r) ∧
        UnitBox.gatherWire js w =
          UnitBox.wireRow ((gridQueries get S m u k).map Prod.fst) ++ false::t := by
  intro vs
  rcases UnitBox.addressed_graph G r with ⟨no,e⟩ | ⟨B,hB,pick,ok⟩
  · rw [UnitBox.WireResult,no] at run
    exact Or.inl ⟨run,e⟩
  · rw [UnitBox.WireResult,pick] at run
    obtain ⟨x,rfl,rows⟩ := run
    refine Or.inr ⟨B,hB,x,rfl,?_,gather_from_wire G r B x t⟩
    have e := ok x rows
    rw [UnitBox.point_address] at e
    exact e

#print axioms gather_cap
#print axioms gather_from_wire
#print axioms gather_graph
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
