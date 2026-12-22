import Polylog.SlotQuery

/-! A single machine evaluates the entire adaptive decision phase.
The input here is the template and its unary number of proposals.
Recovery from the resulting mask is a separate computation. -/
namespace Polylog.Shared.LP.Model
open Exact Exact.Votes Exact.Faces
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

def plan := (D.integral m).template (D.cap m) (orderKeys (D.dataRows m))
  (D.flags m) (List.finRange _)

theorem plan_implements : Implements (D.fixedAsk m) Layout.askBits (D.plan m).encode
    (D.schedule m) (D.thresholdCap m) := by
  intro bs _
  let s := replayMask (D.schedule m) (D.thresholdCap m) bs
  let q := D.asBox m ((D.integral m).fixed (D.cap m) s.1 s.2)
  exact Layout.test_eq (D.plan m) bs q
    ((D.integral m).template_query (D.cap m) (orderKeys (D.dataRows m))
      (D.flags m) (List.finRange _) (D.flags_nodup m) (D.covers m) bs)

def job := (D.plan m,(D.schedule m).length)

def accepted (a : Bool × List Bool) :=
  if a.1 then some (replayMask (D.schedule m) (D.thresholdCap m) a.2).1 else none

def finish (a : Bool × List Bool) :=
  (((D.accepted m a).map (D.recoverByBird m)).map (decode (D.dataRows m))).map D.output

theorem accepted_eq :
    D.accepted m (Layout.decisions (D.job m)) = D.oneScan m :=
  via_mask _ _ _ _ (D.plan_implements m)

theorem finish_eq : D.finish m (Layout.decisions (D.job m)) = D.run m := by
  rw [finish,accepted_eq,← runScan_eq]
  rfl

theorem decision_phase :
    ∃ a : Bool × List Bool, D.finish m a = D.run m ∧ a.2.length = (D.schedule m).length ∧
      Realized Layout.askBits Layout.ask_machine ((D.plan m).encode,(D.schedule m).length) a := by
  refine ⟨Layout.decisions (D.job m),D.finish_eq m,?_,?_⟩
  · rw [Layout.decisions,answers_length]
    rfl
  · simp only [Layout.decisions,job]
    exact answers_outputs _ _ _

end Polylog.Shared.LP.Model
