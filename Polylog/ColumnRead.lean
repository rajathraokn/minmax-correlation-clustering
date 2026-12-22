import Polylog.ColumnPlan

namespace Polylog.Exact.Faces.Program
open Votes OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
variable {I K : Type} [DecidableEq I] [DecidableEq K] {m n : ℕ}
    (P : Program I K) (d : Fin m ≃ I ⊕ K) (e : Fin n ≃ K) (pos : I ⊕ K → ℕ)

def table : Columns :=
  ⟨List.ofFn fun j => Columns.switches d pos (fun i => P.left i (e j)),
    Columns.switches d pos P.right⟩

theorem table_eq (bs : List Bool) (s : Finset (I ⊕ K))
    (h : ∀ i, i ∈ s ↔ enabled bs (pos i) = true) :
    Columns.assemble (pairBits (code bs,(P.table d e pos).encode)) =
      SavedBird.equations d e (P.matrix s) (P.target s) := by
  rw [Columns.assemble_eq,table]
  simp only [List.map_ofFn,Function.comp_def,Columns.material_eq d pos bs s h]
  rfl

variable [Fintype I] [Fintype K]

theorem table_solution (bs : List Bool) (s : Finset (I ⊕ K))
    (h : ∀ i, i ∈ s ↔ enabled bs (pos i) = true) :
    SavedBird.reconstruct (Columns.assemble (pairBits (code bs,(P.table d e pos).encode))) =
      RationalMatrix.rowEncode (fun j => P.recover s (e j)) := by
  rw [table_eq _ _ _ _ _ _ h,SavedBird.reconstruct_eq]
  rfl

end Polylog.Exact.Faces.Program
