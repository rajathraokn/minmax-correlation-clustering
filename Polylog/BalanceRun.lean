import Polylog.TimerRun

/-! Vertex names are ordinals of the sorted universe. The full-domain encoding allows direct lookup, including zero and repeated labels. -/

namespace Polylog.Exact.ScoreBits
open Compile Work Fund
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open Fund.Packed (rational rational_eq rational_length)
open Fund.Packed.Numeric (scalars input_bits sumWords sum_machine sum_correct)
open BinaryRational (encode)
open JointBits (mul mul_machine mul_eq scale scale_machine scale_eq)
open ProbeBits (leQ leQ_machine leQ_eq)
open ReadBits (firstCode firstCode_machine firstCode_eq everyRow everyRow_machine everyRow_eq)
attribute [local irreducible] WordList.mapWith
open ActiveBits (atMost atMost_eq atMost_machine)
open ScaleInput (add add_eq prod prod_eq)
open StripBits (plusQ plusQ_machine)
attribute [local irreducible] JointBits.mul JointBits.scale ProbeBits.leQ
attribute [local irreducible] productOf coefficient factorWord
open Shared.LP
open ScaleInput (node)
open LabelBits (book vector Capped)
open Tally (Below)
open BinaryRational (natWords natWords_computes natWords_bits)
open EpochBits (ratio ratio_machine ratio_eq)

section
def cellAt (v col : Word) := WordList.Lookup.run (pairBits (v,col))

noncomputable def cellAt_machine {a b : Word → Word} (v : PolyComputes a) (col : PolyComputes b) :
    PolyComputes (fun w => cellAt (a w) (b w)) :=
  after (v.pair col) WordList.Lookup.run_computes

theorem cellAt_eq {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    (full : G.verts = Finset.univ) (f : V → ℕ) (v : V) :
    cellAt (node v) (LabelBits.vector G f) = (f v).bits := by
  have mem : v ∈ (Finset.univ : Finset V).sort := by simp
  rw [cellAt,ScaleInput.node,LabelBits.vector,full,listKey,WordList.Lookup.run_encode,
    List.getElem?_map,List.getElem?_map,List.getElem?_idxOf mem]
  rfl

noncomputable def ledgerPower (base cap col v : Word) :=
  powerQ base (Fill.run Fill.reach (cellAt v col) cap)

noncomputable def ledgerPower_machine {a b c d : Word → Word}
    (q : PolyComputes a) (cap : PolyComputes b) (col : PolyComputes c) (v : PolyComputes d) :
    PolyComputes (fun w => ledgerPower (a w) (b w) (c w) (d w)) :=
  powerQ_machine q (Fill.run_machine Fill.reach_machine (cellAt_machine v col) cap)

theorem ledgerPower_eq {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    (full : G.verts = Finset.univ) (q : ℚ) (f : V → ℕ) (v : V) {p : ℕ} (h : f v ≤ p) :
    ledgerPower (encode q) (List.replicate p true) (LabelBits.vector G f) (node v) = encode (q^f v) := by
  rw [ledgerPower,cellAt_eq full,Fill.reach_eq _ _ (by rw [List.length_replicate]; exact h),
    powerQ_eq,List.length_replicate]
end

/-! Compute credit from the two ledger columns using the single common power bound supplied by timing. -/

section
noncomputable def balance (time ledger v : Word) :=
  mul (ledgerPower (encode 4) (items time) (extractPrefix ledger) v)
    (ledgerPower (difference (encode 1) (context time)) (items time) (discardPrefix ledger) v)

noncomputable def balance_machine {a b c : Word → Word}
    (t : PolyComputes a) (l : PolyComputes b) (v : PolyComputes c) :
    PolyComputes (fun w => balance (a w) (b w) (c w)) :=
  let clock := after t items_computes
  let base := difference_machine (const_computes (encode 1)) (after t context_computes)
  mul_machine (ledgerPower_machine (const_computes _) clock (first l) v)
    (ledgerPower_machine base clock (second l) v)

theorem balance_eq {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    (full : G.verts = Finset.univ) {b : ℕ} (ok : (chooseScale G.verts.card b).Valid)
    {cap s : Ledger V} (last : Capped G b cap) (le : Below s cap) (v : V) :
    balance (timing (chooseScale G.verts.card b)) (book G s) (node v) =
      encode (account s.entries s.payments (chooseScale G.verts.card b).R v) := by
  have hv : v ∈ G.verts := by rw [full]; simp
  have ue := (le v).1.trans ((last v hv).1.trans (ledger_clocks ok).1)
  have ud := (le v).2.trans ((last v hv).2.trans (ledger_clocks ok).2)
  simp only [balance,timing,LabelBits.book,extractPrefix_pairBits,discardPrefix_pairBits,
    items_pack,context_pack,difference_eq,ledgerPower_eq full _ s.entries v ue,
    ledgerPower_eq full _ s.payments v ud,mul_eq,account,credit]
end

/-! Compute both coefficients from one credit. Only the second coefficient receives the sweep multiplier. -/

section
def coefficients (time x rankRow : Word) :=
  pack x (mul (plusQ (encode 1) (context time)) x) rankRow

noncomputable def coefficients_machine {a b d : Word → Word}
    (time : PolyComputes a) (x : PolyComputes b) (row : PolyComputes d) :
    PolyComputes (fun w => coefficients (a w) (b w) (d w)) :=
  let gain := plusQ_machine (const_computes (encode 1)) (after time context_computes)
  pack_computes x (mul_machine gain x) row

theorem coefficients_eq (A : Scale) (x : ℚ) (row : Word) :
    coefficients (timing A) (encode x) row = entry x ((1+discount A.R)*x) row := by
  rw [coefficients,timing,context_pack,StripBits.plusQ,BinaryRational.addWords_pair,mul_eq,entry]
end

end Polylog.Exact.ScoreBits
