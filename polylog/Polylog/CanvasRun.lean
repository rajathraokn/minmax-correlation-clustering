import Polylog.PaintRun

/-! The bit length of the initial word pays for the vertex count and incoming tape. The live allowance covers the state, one leading tag and the unread suffix. -/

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
open Polynomial (X)

noncomputable def bagCost (w : Polynomial ℕ) := X * (2*w+2)

noncomputable def colorCost : Polynomial ℕ :=
  let ledger := 2*bagCost (2*X) + 1 + bagCost (8*X*(2*X+1))
  2*bagCost X + 2*X + (2*bagCost X + 1 + ledger) + 2

noncomputable def liveCost : Polynomial ℕ := 2*colorCost+1+X+1

theorem colorCost_eq (n : ℕ) : colorCost.eval n = colorLimit n := by
  simp only [colorCost,bagCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_one,colorLimit,SizeBits.packLimit,pairLimit,
    LabelBits.bookLimit,bagBound]

theorem liveCost_eq (n : ℕ) : liveCost.eval n = 2*colorLimit n+1+n+1 := by
  simp only [liveCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_one,colorCost_eq]

theorem value_length (c t : Word) :
    (valueWord c t).length = 2*c.length+1+t.length+1 := by
  rw [valueWord,List.length_cons,pairBits_length]

theorem tape_suffix {A : Type} (enc : A → Word) (u v : List A) :
    (listKey enc v).length ≤ (listKey enc (u ++ v)).length := by
  rw [listKey,listKey,List.map_append,WordList.length_encode_append]
  exact Nat.le_add_left _ _
end

/-! A successful prefix carries one bounded coloring and precisely a suffix of the initial replies. A child request is excluded by the leading tag. -/

section
variable {V J X : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    {job : J → Word} {legal : J → Replay.Answer V → Prop} {N : ℕ}

omit [Fintype V] in
theorem live_length {r : Read J (Replay.Answer V) X} {x : X} {c : Word} {f : Word → Word}
    (run : Runs job (answer G) legal r x c f) {h : List (Replay.Answer V)}
    (valid : Valid legal r h) (size : c.length ≤ colorLimit G.verts.card)
    (verts : G.verts.card ≤ N) (tape : (listKey (answer G) h).length ≤ N)
    (live : (f (listKey (answer G) h)).head?.getD false = false) :
    (f (listKey (answer G) h)).length ≤ liveCost.eval N := by
  rcases run h valid with ⟨j,_,eq⟩ | ⟨u,v,rfl,_,eq⟩
  · rw [eq] at live
    contradiction
  · have csize : c.length ≤ colorLimit N := by
      rw [← colorCost_eq]
      exact size.trans ((colorCost_eq G.verts.card).symm.le.trans (polynomial_monotone colorCost verts))
    have tl := (tape_suffix (answer G) u v).trans tape
    rw [eq,value_length,liveCost_eq]
    omega
end

/-! The cap at the final round pays for every successful intermediate coloring. Use the prefix theorem at exactly the number of steps executed. -/

section
variable {V J : Type} [LinearOrder V] [Fintype V] {G : Graph V} {job : J → Word}
    {legal : J → Replay.Answer V → Prop} {p : Move J V} {g : Rounds.Step V (Ledger V)}
    {f : Word → Word} {env : Word} {cap : Ledger V} {n N b : ℕ}

theorem paint_live (moves : Moves G job legal cap p g f env)
    (names : extractPrefix env = setKey node G.verts) (growth : ∀ Z s, Below s (g Z s).2)
    (full : G.verts = Finset.univ) (pos : 0 < G.verts.card) (hb : 0 < b)
    (bound : LabelBits.Capped G b cap)
    {s : Bare.Colors V} (sub : s.live ⊆ G.verts) (valid : stamped s)
    (last : Below (Rounds.run g n s.live s.book).2 cap) (count : s.count+n ≤ G.verts.card)
    {h : List (Replay.Answer V)} (ok : Valid legal (paint p n s) h)
    (verts : G.verts.card ≤ N) (tape : (listKey (answer G) h).length ≤ N)
    (i : ℕ) (le : i ≤ n) :
    let w := (stroke f env)^[i] (valueWord (colors G s) (listKey (answer G) h))
    w.head?.getD false = false → w.length ≤ liveCost.eval N := by
  obtain ⟨run,stamp,c,paid⟩ := paint_prefix moves names growth le sub valid last
  have lab := color_size full pos hb bound stamp
    (c.trans ((Nat.add_le_add_left le _).trans count)) paid
  exact live_length run (ok.earlier le) lab verts tape
end

end Polylog.Exact.ReadBits
