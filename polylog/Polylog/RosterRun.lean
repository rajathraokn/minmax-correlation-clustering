import Polylog.BoardRun

/-! Enumerate local opponent ordinals directly from the list length, even when two list entries have the same encoding. -/

namespace Polylog.Exact.DialBits
open Compile Work Fund Anchor Padded
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node node_injective)
open ActiveBits (atMost atMost_machine atMost_eq)
open JointBits (scale scale_eq scale_machine mul mul_eq mul_machine)
open ProbeBits (data leQ leQ_eq leQ_machine sieve sieve_machine sieve_eq sieve_set)
open QueryBits (rowAvg rowAvg_machine rowAvg_eq)
open BinaryRational (encode natWords natWords_bits natWords_computes)
open StripBits (plusQ plusQ_machine rowAt rowAt_machine rowAt_eq cheap cheap_machine cheap_eq)
attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset
attribute [local irreducible] StripBits.rowAt ProbeBits.sieve
open Windows (Pivot)
open RadialBits (Knows signs flagsAt flagsAt_machine)
open ScoreBits (Ranks SuppliesRanks rankRows rankRows_ok)
attribute [local irreducible] RadialBits.flagsAt DialBits.retained

section
def ordinal {n : ℕ} (i : Fin n) := i.val.bits

theorem ordinal_injective {n : ℕ} : Function.Injective (ordinal (n := n)) :=
  fun _ _ h => Fin.ext (bits_injection h)

noncomputable def counters (xs : Word) := indices (Unary.count xs)

noncomputable def counters_machine : PolyComputes counters :=
  let m := after Unary.count_machine indices_machine
  m

theorem counters_eq {A : Type} (c : A → Word) (xs : List A) :
    counters (listKey c xs) = listKey ordinal (List.finRange xs.length) := by
  rw [counters,listKey,Unary.count_eq,indices_eq,List.length_replicate,List.length_map,listKey]
  apply congrArg WordList.encode
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [ordinal]

theorem opponent_eq {V : Type} [LinearOrder V] [Fintype V] (F : Scene V) (c : V)
    (i : Table.Index F c) :
    pairBits (node c,ScoreBits.cellAt (ordinal i) (listKey node (opponents F c))) =
      duo node node (Table.pair F c i) := by
  rw [ScoreBits.cellAt,ordinal,PadBits.read_at]
  rfl
end

/-! Attach an opponent record while preserving the original index. A repeated key in a later schedule uses the same read-only record. -/

section
def attach (build : Word → Word) (w : Word) := pairBits (discardPrefix w,build w)

noncomputable def attach_machine {build : Word → Word} (m : PolyComputes build) :
    PolyComputes (attach build) :=
  discardPrefix_computes.pair m

noncomputable def assemble (build : Word → Word) (env keys : Word) :=
  walk (attach build) env keys

noncomputable def assemble_machine {build a b : Word → Word} (m : PolyComputes build)
    (env : PolyComputes a) (keys : PolyComputes b) :
    PolyComputes (fun w => assemble build (a w) (b w)) :=
  walk_machine (attach_machine m) env keys

theorem assemble_eq {I : Type} (build : Word → Word) (env : Word) (key : I → Word) (l : List I) :
    assemble build env (listKey key l) = board key (fun i => build (pairBits (env,key i))) l := by
  refine walk_eq l key (fun i => pairBits (key i,build (pairBits (env,key i)))) (fun i _ => ?_)
  rw [attach,discardPrefix_pairBits]
end

/-! Generate every required row without a validity assumption on the physical ordering of equal coordinates. -/

section
theorem ready_of_build {V : Type} [LinearOrder V] [Fintype V] {n : ℕ}
    (B : Bank V (Fin n)) (y : Fin n → V → ℚ) (build : Word → Word) (env : Word)
    (ok : ∀ i, Represents B y i (build (pairBits (env,ordinal i)))) :
    Ready B y ordinal (List.finRange n) (assemble build env (listKey ordinal (List.finRange n))) :=
  ⟨ordinal_injective,List.mem_finRange,_,assemble_eq build env ordinal (List.finRange n),ok⟩
end

end Polylog.Exact.DialBits
