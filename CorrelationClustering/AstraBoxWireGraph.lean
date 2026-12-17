import CorrelationClustering.AstraBoxWire
import CorrelationClustering.AstraBoxAddressGraph

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec

def roundWire {n : ℕ} (r : ℕ) (out : List Bool) : (Fin n → Fin n) × List Bool :=
  let vs := List.finRange n
  let p := wireSplit out
  match readPointWord p.1 with
  | none => (id,p.2)
  | some (B,f) => (roundArray vs (fun c => f (colAddress vs r c)) B r,p.2)

theorem wire_graph {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) (t out : List Bool)
    (run : WireResult (graphKeys (List.finRange n) G.pos G.neg r n) t out) :
    roundWire r out = (cluster G r,t) := by
  rcases addressed_graph G r with ⟨no,eq⟩ | ⟨B,_,pick,ok⟩
  · rw [WireResult,no] at run
    rw [run,roundWire,wire_split,eq]
    rfl
  · rw [WireResult,pick] at run
    obtain ⟨x,rfl,rows⟩ := run
    simp only [roundWire,wire_split,wire_point]
    exact congrArg (fun f => (f,t)) (ok x rows)

#print axioms wire_graph
end CorrelationClustering.Astra.UnitBox
