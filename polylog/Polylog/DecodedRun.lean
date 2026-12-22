import Polylog.BalanceRun
import Polylog.SwitchRun
import Polylog.LogCostRun

/-! Read a label with the same ordinal used at input. The first output bit records success, even for an empty vector. -/

namespace Polylog.Exact.Output
open Compile Polylog.Units
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open BinaryArithmetic (value value_bits)
open LabelBits (labels vector)
open Induced (name solveOn extend)
open ScoreBits (cellAt cellAt_eq)

section
variable {V : Type} [LinearOrder V] (G : Graph V)

def decode (out : Word) (v : V) :=
  if v ∈ G.verts then value (cellAt (name G v) out.tail) else 0

theorem read_encoded (f : V → ℕ) {v : V} (hv : v ∈ G.verts) :
    decode G (labels G (some f)) v = f v := by
  let u : G.verts := ⟨v,hv⟩
  have eq : LabelBits.vector G f = LabelBits.vector (Induced.focus G) (Induced.restrict G f) := by
    rw [LabelBits.vector,LabelBits.vector,← Induced.order G,List.map_map]
    rfl
  rw [decode,ite_eq_left hv,labels,List.tail_cons,eq,name,dite_eq_left hv,
    cellAt_eq (G := Induced.focus G) rfl _ u,value_bits]
  rfl

theorem decode_extended (f : G.verts → ℕ) :
    decode G (labels G (some (extend G f))) = extend G f := by
  funext v
  by_cases h : v ∈ G.verts
  · exact read_encoded G _ h
  · simp [decode,extend,h]
end

/-! The decoded function agrees everywhere with a successful induced answer, including the zero extension away from the listed vertices. -/

section
variable {V : Type} [LinearOrder V] (G : Graph V) [DecidableRel G.hard]

theorem decode_result {b : ℕ} {hb : 0 < b} {f : V → ℕ} (hit : solveOn G b hb = some f) :
    decode G (labels G (some f)) = f := by
  unfold solveOn at hit
  cases h : Fund.solve (Induced.focus G) b hb with
  | none => rw [h] at hit; contradiction
  | some g =>
    rw [h,Option.map_some,Option.some.injEq] at hit
    subst f
    exact decode_extended G g

def Correct (ε : ℝ) (out : Word) :=
  out.head? = some true ∧ G.feasible (decode G out) ∧
  ∃ g, optimum G g ∧
    (worst G (decode G out) : ℝ) ≤ Induced.factor ε *
      Real.log (2*(G.verts.card:ℝ))^(3+ε) * (worst G g : ℝ)
end

/-! One uniform local interpreter for each fixed scale suffices. The polynomial machine and the approximation constant are chosen before the input type and weights. -/

section
def LocalInterpreters : Prop :=
  ∀ b : ℕ, 0 < b → ∃ f : Word → Word, Nonempty (PolyComputes f) ∧ ReadBits.TurnReady b f

def Approximation (ε : ℝ) : Prop :=
  ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ (V : Type) [LinearOrder V] (G : Graph V) [DecidableRel G.hard],
      (∃ h, G.feasible h) → Correct G ε (run (graph (name G) G))

theorem from_interpreters (machines : LocalInterpreters) (ε : ℝ)
    (he : 0 < ε) : Approximation ε := by
  obtain ⟨b,hb,semantic⟩ := Induced.natural_approximation ε he
  obtain ⟨f,⟨mf⟩,ok⟩ := machines b hb
  obtain ⟨run,mr,eq⟩ := ReadBits.uniform_with_turn hb mf ok
  refine ⟨run,mr,?_⟩
  intro V ord G rel feasible
  obtain ⟨u,g,hit,valid,opt,le⟩ := semantic V G feasible
  rw [eq G,hit,Correct,decode_result G hit]
  exact ⟨rfl,valid,g,opt,le⟩
end

end Polylog.Exact.Output
