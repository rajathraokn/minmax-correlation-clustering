import Polylog.RosterRun

/-! The size cutoff is applied before counting strips, including when a large local set falls back to the empty set. -/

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
open Fund.Packed (axes)
open LevelBits (vectorWord)
open ProbeBits (matrix matrix_machine)
attribute [local irreducible] WindowBits.project StripBits.subset

section
noncomputable def clipped (s y : Word) :=
  if ActiveBits.atMost (amount y) s then y else []

noncomputable def clipped_machine {a b : Word → Word} (s : PolyComputes a) (y : PolyComputes b) :
    PolyComputes (fun x => clipped (a x) (b x)) :=
  (ActiveBits.atMost_machine (after y amount_machine) s).cond y (const_computes [])

theorem clipped_eq {V : Type} [LinearOrder V] [Fintype V] (T : Table V) (F : Scene V) (c : V) :
    clipped T.s.bits (setKey node (F.localSet c)) = setKey node (T.bank F c).pts := by
  simp only [clipped,amount_eq,ActiveBits.atMost_eq,decide_eq_true_eq]
  by_cases small : (F.localSet c).card ≤ T.s
  · rw [ite_eq_left small,Table.bank]
    simp only [ite_eq_left small]
  · rw [ite_eq_right small,Table.bank]
    simp only [ite_eq_right small,setKey,Finset.sort_empty,listKey,List.map_nil]
    rfl

def ranges (p h : ℕ) :=
  pack (List.replicate p true) h.bits (listKey Nat.bits (List.range (p-8*h)))

theorem ranges_eq (A : Scale) : ranges A.P A.H = SlotBits.bundle A := rfl
end

/-! Use the initial metric to retain the physical strip indices. Store the last metric separately for all subsequent coordinate tests. -/

section
noncomputable def catalogRow (cfg s y a d₀ d : Word) :=
  let ids := retained d₀ a (clipped s y) (items cfg) (context cfg) s
  gauge (UnaryResources.lengthBits (items cfg)) (accum cfg) ids d a

noncomputable def catalogRow_machine {i j k l m n : Word → Word}
    (cfg : PolyComputes i) (s : PolyComputes j) (y : PolyComputes k) (a : PolyComputes l)
    (d₀ : PolyComputes m) (d : PolyComputes n) :
    PolyComputes (fun w => catalogRow (i w) (j w) (k w) (l w) (m w) (n w)) :=
  let u := after cfg items_computes
  let ids := retained_machine d₀ a (clipped_machine s y) u (after cfg context_computes) s
  gauge_machine (after u UnaryResources.lengthBits_computes) (after cfg accum_computes) ids d a

theorem catalogRow_ok {V : Type} [LinearOrder V] [Fintype V] (T : Table V) (F : Scene V)
    (c : V) (i : Table.Index F c) :
    Represents (T.bank F c) (T.values F c) i
      (catalogRow (ranges T.slots T.H) T.s.bits (setKey node (F.localSet c))
        (setKey node (F.A c)) (data node (T.metric 0 (Table.pair F c i)))
        (data node (T.metric T.N (Table.pair F c i)))) := by
  let B := T.bank F c
  have ids := retained_eq B i (T.metric 0 (Table.pair F c i)) (F.A c) rfl
  dsimp only [catalogRow,ranges]
  rw [items_pack,accum_pack,context_pack,UnaryResources.lengthBits_eq,List.length_replicate,clipped_eq T F c]
  change Represents B _ i
    (gauge B.P.bits (listKey Nat.bits (List.range B.count))
      (retained _ _ (setKey node B.pts) (List.replicate B.P true) B.H.bits B.s.bits) _ _)
  rw [ids]
  exact gauge_ok B (T.values F c) i (T.metric T.N (Table.pair F c i)) (F.A c) (fun _ => rfl)
end

/-! The initial and terminal joint coordinates share the same ordered pair of centers. Both projections use the original ambient order. -/

section
noncomputable def atPair (xs q vec : Word) :=
  matrix xs (WindowBits.project xs q vec)

noncomputable def atPair_machine {a b d : Word → Word}
    (xs : PolyComputes a) (q : PolyComputes b) (vec : PolyComputes d) :
    PolyComputes (fun w => atPair (a w) (b w) (d w)) :=
  matrix_machine xs (WindowBits.project_machine xs q vec)

theorem atPair_eq {V : Type} [LinearOrder V] [Fintype V] (T : Table V)
    (q : V × V) (j : ℕ) :
    atPair (setKey node (Finset.univ : Finset V)) (duo node node q)
      (vectorWord (axes V) (T.path j)) = data node (T.metric j q) := by
  rw [atPair,WindowBits.project_eq node node_injective]
  rfl

noncomputable def rawRow (xs cfg s y a q start stop : Word) :=
  catalogRow cfg s y a (atPair xs q start) (atPair xs q stop)

noncomputable def rawRow_machine {i j k l m n p r : Word → Word}
    (xs : PolyComputes i) (cfg : PolyComputes j) (s : PolyComputes k) (y : PolyComputes l)
    (a : PolyComputes m) (q : PolyComputes n) (start : PolyComputes p) (stop : PolyComputes r) :
    PolyComputes (fun w => rawRow (i w) (j w) (k w) (l w) (m w) (n w) (p w) (r w)) :=
  catalogRow_machine cfg s y a (atPair_machine xs q start) (atPair_machine xs q stop)

theorem rawRow_ok {V : Type} [LinearOrder V] [Fintype V] (T : Table V) (F : Scene V)
    (c : V) (i : Table.Index F c) :
    Represents (T.bank F c) (T.values F c) i
      (rawRow (setKey node (Finset.univ : Finset V)) (ranges T.slots T.H) T.s.bits
        (setKey node (F.localSet c)) (setKey node (F.A c)) (duo node node (Table.pair F c i))
        (vectorWord (axes V) (T.path 0)) (vectorWord (axes V) (T.path T.N))) := by
  rw [rawRow,atPair_eq T _ 0,atPair_eq T _ T.N]
  exact catalogRow_ok T F c i
end

end Polylog.Exact.DialBits
