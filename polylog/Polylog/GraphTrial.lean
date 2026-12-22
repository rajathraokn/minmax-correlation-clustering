import Polylog.GraphHigh

/-! The retained clauses and binary trial ticks are the only auxiliary
inputs. The machine creates its own resolution from the vertex count.
The exponent parameter is fixed before the graph. -/
namespace Polylog.Exact.ScaleInput
open Shared.LP Work
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Compile
open SparseBits (after)
open BinaryArithmetic
attribute [local irreducible] WordList.mapWith
open WordList.Fold
open Shared (Net)

noncomputable def mesh (b : ℕ) (w : Word) :=
  Fill.meshWord b (Unary.count (vertices w))

noncomputable def mesh_machine (b : ℕ) (hb : 0 < b) : PolyComputes (mesh b) :=
  let proof := after (after vertices_machine Unary.count_machine) (Fill.mesh_machine b hb)
  proof

variable {V : Type} [LinearOrder V] (c : V → Word) (G : Graph V) [DecidableRel G.hard]

theorem mesh_eq (b : ℕ) (hb : 0 < b) :
    mesh b (graph c G) = List.replicate (chooseScale G.verts.card b).meshSize true := by
  rw [mesh,Fill.mesh_eq b hb,vertices_eq,setKey,listKey,Unary.count_eq,List.length_replicate,
    List.length_map,Finset.length_sort]

def trialInput (k : ℕ) (T : Net V) :=
  pack (graph c G) k.bits (listKey (clause c) (T.emit G.verts 0 1))

noncomputable def makeTrial (b : ℕ) (x : Word) :=
  let w := items x
  pack w (ratio (pairBits (den w,context x))) (pairBits (accum x,mesh b w))

noncomputable def makeTrial_machine (b : ℕ) (hb : 0 < b) : PolyComputes (makeTrial b) :=
  let d := after items_computes den_machine
  let price := after (d.pair context_computes) ratio_machine
  pack_computes items_computes price (accum_computes.pair (after items_computes (mesh_machine b hb)))

theorem makeTrial_eq (b : ℕ) (hb : 0 < b) (k : ℕ) (T : Net V) :
    makeTrial b (trialInput c G k T) = problem c G ((k:ℚ) / Units.den G) T
      (chooseScale G.verts.card b).meshSize := by
  simp only [makeTrial,trialInput,items_pack,context_pack,accum_pack,den_eq,ratio_eq,mesh_eq c G b hb,
    problem]

variable [Fintype V]

def trialValues (b k : ℕ) (T : Net V) :=
  result (mainModel G ((k:ℚ) / Units.den G) T) (chooseScale G.verts.card b).meshSize

theorem uniform_trial (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ {V : Type} [LinearOrder V] [Fintype V] (c : V → Word), Function.Injective c →
      ∀ (G : Graph V) [DecidableRel G.hard], G.verts = Finset.univ →
      ∀ (k : ℕ) (T : Net V),
        run (trialInput c G k T) = Model.vectorCode (trialValues G b k T) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := uniform_decision
  refine ⟨g ∘ makeTrial b,⟨(makeTrial_machine b hb).comp hg⟩,?_⟩
  intro V ord ft c hc G rel full k T
  rw [Function.comp_apply,makeTrial_eq c G b hb,eq c hc G full,trialValues]

end Polylog.Exact.ScaleInput
