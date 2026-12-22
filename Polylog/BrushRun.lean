import Polylog.TintRun

/-! The changing state contains a live domain, a counter, and a complete output word. The final projection is therefore just the third field. The initial counter is zero. -/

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

section
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V)

def colors (s : Bare.Colors V) :=
  pack (setKey node s.live) s.count.bits (answer G (Bare.output s))

def sideWord (a : Side V) := pairBits (flag a.1,book G a.2)

def fresh (domain ledger : Word) := pack domain [] (LabelBits.emptyOutput ledger)

noncomputable def fresh_machine {d l : Word → Word} (D : PolyComputes d) (L : PolyComputes l) :
    PolyComputes (fun w => fresh (d w) (l w)) :=
  pack_computes D (const_computes []) (LabelBits.empty_machine L)

theorem fresh_eq (U : Finset V) (s : Ledger V) :
    fresh (setKey node U) (book G s) = colors G (Bare.fresh U s) := by
  rw [fresh,LabelBits.empty_eq]
  rfl

theorem output_eq (s : Bare.Colors V) :
    accum (colors G s) = answer G (Bare.output s) := accum_pack _ _ _

theorem colors_live (s : Bare.Colors V) : items (colors G s) = setKey node s.live :=
  items_pack _ _ _

theorem colors_book (s : Bare.Colors V) : discardPrefix (accum (colors G s)) = book G s.book := by
  rw [output_eq,answer,discardPrefix_pairBits]
  rfl
end

/-! Apply the new side once, updating the domain and label vector in parallel. Copy the new ledger unchanged. -/

section
noncomputable def brush (names state result : Word) :=
  let mask := extractPrefix result
  let old := extractPrefix (accum state)
  let count := context state
  pack (leftover (items state) mask) (increment count)
    (pairBits (tint names count old mask,discardPrefix result))

noncomputable def brush_machine {a b d : Word → Word} (names : PolyComputes a)
    (state : PolyComputes b) (result : PolyComputes d) :
    PolyComputes (fun w => brush (a w) (b w) (d w)) :=
  let mask := first result
  let old := first (after state accum_computes)
  let count := after state context_computes
  pack_computes (leftover_machine (after state items_computes) mask) (increment_machine count)
    ((tint_machine names count old mask).pair (second result))

theorem brush_eq {V : Type} [LinearOrder V] [Fintype V] (G : Graph V)
    {s : Bare.Colors V} (valid : stamped s) (a : Side V) :
    brush (setKey node G.verts) (colors G s) (sideWord G a) = colors G (colored s a) := by
  have lab : extractPrefix (accum (colors G s)) = LabelBits.vector G (Bare.output s).1 := by
    rw [output_eq,answer,extractPrefix_pairBits]
  have count : context (colors G s) = s.count.bits := context_pack _ _ _
  simp only [brush,sideWord,extractPrefix_pairBits,discardPrefix_pairBits,colors_live,lab,count,
    leftover_eq,tint_eq G valid a,increment,value_bits]
  rfl
end

/-! Every reached coloring state fits the same allowance. It suffices to bound the number of rounds and to dominate the current ledger by the cap on the final ledger. -/

section
def colorLimit (n : ℕ) :=
  SizeBits.packLimit (bagBound n n) n (pairLimit (bagBound n n) (LabelBits.bookLimit n))

theorem color_size {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    {b : ℕ} {cap : Ledger V} {s : Bare.Colors V} (full : G.verts = Finset.univ)
    (pos : 0 < G.verts.card) (hb : 0 < b) (last : LabelBits.Capped G b cap)
    (valid : stamped s) (count : s.count ≤ G.verts.card) (le : Tally.Below s.book cap) :
    (colors G s).length ≤ colorLimit G.verts.card := by
  have domain := FlatNet.domain_size (show Fintype.card V ≤ G.verts.card by
      rw [full,Finset.card_univ]) s.live
  have small : s.count.bits.length ≤ G.verts.card := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact count.trans_lt Nat.lt_two_pow_self
  have labels := LabelBits.vector_length G (Bare.output s).1
    (b := G.verts.card) (fun v _ => (Replay.stamped_le valid v).trans count)
  exact SizeBits.pack_size domain small (pair_size labels (LabelBits.book_size pos hb last le))
end

end Polylog.Exact.ReadBits
