import CorrelationClustering.AstraBoxWire

namespace CorrelationClustering.Astra.UnitBox

def readSlot (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | j+2 => f j

/-- Only consume the selected LP point on the success branch. -/
def gatherWire (js : List ℕ) (w : List Bool) :=
  let p := wireSplit w
  match readPointWord p.1 with
  | none => []
  | some (_,f) => wireRow (js.map (readSlot f)) ++ false::p.2

theorem gather_wire {d : ℕ} (x : Fin d → ℚ) (B : ℕ) (js : List ℕ) (t : List Bool) :
    gatherWire js (wirePair (pointWord B x) t) =
      wireRow (js.map (fun j => ((0:ℚ)::1::List.ofFn x)[j]?.getD 0)) ++ false::t := by
  have e : readSlot (pointAt x) = fun j => ((0:ℚ)::1::List.ofFn x)[j]?.getD 0 := by
    funext j
    match j with
    | 0 | 1 => rfl
    | j+2 => rw [readSlot,point_at]; rfl
  simp only [gatherWire,wire_split,wire_point,e]

#print axioms gather_wire
end CorrelationClustering.Astra.UnitBox
