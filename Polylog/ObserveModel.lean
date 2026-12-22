import Polylog.ObserveSolver

/-! Any requested coordinates, in any order, including repeats.
Their representations as affine forms are supplied with the LP.
The first half of a feasible answer gives the chosen point and the
second half gives the slack variables. -/
namespace Polylog.Shared.LP.Model
open Exact OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Turing
variable {V I : Type} [DecidableEq V] [DecidableEq I]

def forms (D : Model V I) (l : List I) :=
  (l.map fun i => (D.coord i).move (slot 0)) ++ l.map D.q

def values (l : List I) (u : (I → ℚ) × (I → ℚ)) := l.map u.1 ++ l.map u.2

omit [DecidableEq V] in
theorem forms_eq (D : Model V I) (l : List I) (z : Memory V) :
    (D.forms l).map (Aff.eval z) = values l (D.output z) := by
  simp only [forms,values,output,List.map_append,List.map_map,Function.comp_def,eval_move]
  rfl

theorem observed_eq (D : Model V I) (m : ℕ) (l : List I) :
    SparseBits.observed (packedProblem (D,m)) (D.forms l) =
      (D.run m).map (values l) := by
  rw [← primal_run]
  change ((D.primal m).map fun f => (D.forms l).map (Aff.eval (decode (D.dataRows m) f))) = _
  simp only [Option.map_map,Function.comp_def,forms_eq]

variable (k : Var V → UnitBox.Word) (inj : Function.Injective k)

def requestCode (p : Model V I × ℕ × List I) :=
  pairBits (sparseCode k (p.1,p.2.1),SparseBits.rows k (p.1.forms p.2.2))

def requested (p : Model V I × ℕ × List I) :=
  (p.1.run p.2.1).map (values p.2.2)

include inj

theorem request_polynomial : Nonempty
    (TM2ComputableInPolyTime (requestCode k) vectorCode (requested (V := V) (I := I))) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := SparseBits.observe_uniform
  refine ⟨hg.reencode _ _ ?_⟩
  rintro ⟨D,m,ls⟩
  have h := eq (packedProblem (D,m)) k inj (D.forms ls)
  rw [observed_eq] at h
  exact h

end Polylog.Shared.LP.Model
