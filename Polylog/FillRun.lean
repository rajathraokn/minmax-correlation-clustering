import Polylog.QuotaRun

/-! In the bit representation the context begins with the entire ordered vertex list. Its length pays for the graph size before the first move. The initial word separately contains every supplied reply. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)
open Replay (Answer)
open Replay.Matched (lastBook)
open LabelBits (answer book vector)
open ScaleInput (node node_injective)
open ProbeBits (sieve sieve_set sieve_machine)
open Replay (Side colored stamped)
open BinaryArithmetic (value value_bits)
open Replay (Move paint)
open Tally (Below)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick

section
theorem vertex_length {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {env : Word}
    (names : extractPrefix env = setKey node G.verts) : G.verts.card ≤ env.length := by
  have len := WordList.length_le_encode (G.verts.sort.map node)
  change (G.verts.sort.map node).length ≤ (setKey node G.verts).length at len
  rw [← names,List.length_map,Finset.length_sort] at len
  exact len.trans (extractPrefix_length env)

theorem Runs.restrict {J A X : Type} {job : J → Word} {ans : A → Word} {legal : J → A → Prop}
    {r : Read J A X} {x : X} {c : Word} {f g : Word → Word}
    (run : Runs job ans legal r x c f)
    (same : ∀ h, Valid legal r h → g (listKey ans h) = f (listKey ans h)) :
    Runs job ans legal r x c g := by
  intro h valid
  rw [same h valid]
  exact run h valid

variable {f : Word → Word} (m : PolyComputes (act f))

noncomputable def fill (env U s tape : Word) :=
  replaceValue accum (repeatSteps m U env (valueWord (fresh U s) tape))

noncomputable def fill_machine {a b c d : Word → Word} (env : PolyComputes a) (U : PolyComputes b)
    (s : PolyComputes c) (tape : PolyComputes d) :
    PolyComputes (fun w => fill m (a w) (b w) (c w) (d w)) :=
  replace_machine (repeat_machine m U env (value_machine (fresh_machine U s) tape)) accum_computes
end

/-! Specialize the fold to a valid tape. The initial state can be large because of the tape, but its length is paid directly by the packed input. -/

section
variable {V J : Type} [LinearOrder V] [Fintype V] {G : Graph V} {job : J → Word}
    {legal : J → Replay.Answer V → Prop} {p : Move J V} {g : Rounds.Step V (Ledger V)}
    {f : Word → Word} {env : Word} {cap s : Ledger V} {b : ℕ} {U : Finset V}

theorem apply_fold (m : PolyComputes (act f)) (moves : Moves G job legal cap p g f env)
    (names : extractPrefix env = setKey node G.verts) (growth : ∀ Z t, Below t (g Z t).2)
    (full : G.verts = Finset.univ) (pos : 0 < G.verts.card) (hb : 0 < b)
    (bound : LabelBits.Capped G b cap) (sub : U ⊆ G.verts)
    (last : Below (Rounds.run g U.card U s).2 cap)
    (h : List (Replay.Answer V)) (ok : Valid legal (paint p U.card (Bare.fresh U s)) h) :
    let start := valueWord (colors G (Bare.fresh U s)) (listKey (answer G) h)
    repeatSteps m (setKey node U) env start = (stroke f env)^[U.card] start := by
  intro start
  let xs := U.sort.map node
  have size : xs.length = U.card := by simp only [xs,List.length_map,Finset.length_sort]
  let N := (pack (WordList.encode xs) env start).length
  have verts : G.verts.card ≤ N := by
    have read := vertex_length (G := G) names
    unfold N
    rw [length_pack]
    omega
  have tape : (listKey (answer G) h).length ≤ N := by
    unfold N start
    rw [length_pack,value_length]
    omega
  have count : (Bare.fresh U s).count + U.card ≤ G.verts.card := by
    change 0 + U.card ≤ _
    rw [Nat.zero_add]
    exact Finset.card_le_card sub
  have live := paint_live moves names growth full pos hb bound (s := Bare.fresh U s) sub (Replay.fresh_stamp U s)
    last count ok verts tape
  have result := repeat_eq m xs env start rfl (fun i le => live i (le.trans_eq size))
  rw [size] at result
  exact result
end

/-! A single move implementation suffices for the entire adaptive sequence of rounds. After the last transition the third field is already the complete answer vector and ledger. -/

section
variable {V J : Type} [LinearOrder V] [Fintype V] {G : Graph V} {job : J → Word}
    {legal : J → Replay.Answer V → Prop} {p : Move J V} {g : Rounds.Step V (Ledger V)}
    {f : Word → Word} {env : Word} {cap s : Ledger V} {b : ℕ} {U : Finset V}

theorem fill_run (m : PolyComputes (act f)) (moves : Moves G job legal cap p g f env)
    (names : extractPrefix env = setKey node G.verts) (growth : ∀ Z t, Below t (g Z t).2)
    (full : G.verts = Finset.univ) (pos : 0 < G.verts.card) (hb : 0 < b)
    (bound : LabelBits.Capped G b cap) (sub : U ⊆ G.verts)
    (last : Below (Rounds.run g U.card U s).2 cap) :
    Runs job (answer G) legal (Replay.run p U s) (Rounds.run g U.card U s)
      (answer G (Rounds.run g U.card U s)) (fill m env (setKey node U) (book G s)) := by
  let state := (Bare.paint g)^[U.card] (Bare.fresh U s)
  have proof := (paint_prefix moves names growth (le_refl U.card)
    (s := Bare.fresh U s) sub (Replay.fresh_stamp U s) last).1
  have bounded : Runs job (answer G) legal (paint p U.card (Bare.fresh U s)) state (colors G state)
      (fun h => repeatSteps m (setKey node U) env (valueWord (fresh (setKey node U) (book G s)) h)) := by
    refine proof.restrict (fun h valid => ?_)
    rw [fresh_eq]
    exact apply_fold m moves names growth full pos hb bound sub last h valid
  have done := bounded.map Bare.output accum
  rw [output_eq] at done
  have eq : Bare.output state = Rounds.run g U.card U s := Bare.colors_eq g U.card U s
  rw [eq] at done
  exact done
end

end Polylog.Exact.ReadBits
