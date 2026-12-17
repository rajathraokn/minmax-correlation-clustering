import CorrelationClustering.AstraBoxGather

namespace CorrelationClustering.Astra.UnitBox

def rootSlot (n y x : ℕ) := y*(n*(n*n))+(x*(n*n)+(y*n+x))+2

def rootPlan (n : ℕ) :=
  (List.range n).flatMap fun y => (List.range n).map fun x => rootSlot n y x

theorem root_plan (n : ℕ) : (rootPlan n).length = n*n := by
  suffices ∀ ys : List ℕ,
      (ys.flatMap fun y => (List.range n).map fun x => rootSlot n y x).length = ys.length*n by
    simpa only [rootPlan,List.length_range] using this (List.range n)
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      ih,List.length_cons,Nat.succ_mul,Nat.add_comm n]

/-- Preserve the whole point for later queries and the caller suffix on either branch. -/
def rootReturn (n : ℕ) (w : List Bool) :=
  let word := (wireSplit w).1
  if word = [] then w else wirePair word (gatherWire (rootPlan n) w)

def RootResult (ks : List KeyInput) (t out : List Bool) :=
  ∃ w, WireResult ks t w ∧ out = rootReturn (ks.length-1) w

theorem root_wire {d : ℕ} (x : Fin d → ℚ) (B n : ℕ) (t : List Bool) :
    rootReturn n (wirePair (pointWord B x) t) =
      wirePair (pointWord B x) (wireRow ((rootPlan n).map
        (fun j => ((0:ℚ)::1::List.ofFn x)[j]?.getD 0)) ++ false::t) := by
  have ne : pointWord B x ≠ [] := by
    intro e
    have h := wire_point B x
    rw [e] at h
    contradiction
  simp [rootReturn,wire_split,ne,gather_wire]

#print axioms root_plan
#print axioms root_wire
end CorrelationClustering.Astra.UnitBox
