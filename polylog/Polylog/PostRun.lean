import Polylog.TotalsRun

/-! The local update uses the pre-call ledger, including for a vertex with no matching lower hits. -/

namespace Polylog.Exact.CounterBits
open Compile Work Fund Windows Padded
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node)
open ReadBits (everyRow everyRow_machine everyRow_eq)
open RadialBits (Knows)
open DialBits (Ready bookRank bookRank_eq bookRank_machine bookCoord bookCoord_eq bookCoord_machine
  represents_book lower_eq upper_eq middle_eq hits hits_machine amount amount_machine)
open ProbeBits (sieve sieve_machine sieve_eq)
open ScoreBits (findRank findRank_machine)
open BinaryRational (encode)
attribute [local irreducible] WordList.mapWith WordList.Lookup.run ProbeBits.sieve
attribute [local irreducible] ScoreBits.findRank DialBits.bookCoord DialBits.bookRank

section
theorem row_post {V I : Type} [DecidableEq V] (W : Windows V I) (w : List (I × ℕ))
    (v : V) (S : Finset V) (s : Ledger V) :
    row (s.post S W w) v =
      if v ∈ S then
        pairBits ((s.entries v + if W.live w v then (WindowLogic.lowerHits W w v).length else 0).bits,
          (s.payments v + if w.all (WindowLogic.passed W v) then 1 else 0).bits)
      else row s v := by
  change duo Nat.bits Nat.bits ((s.post S W w).entries v,(s.post S W w).payments v) = _
  rw [WindowLogic.post_eq]
  split <;> rfl

noncomputable def payOne (w : Word) :=
  let env := items w
  payments (pack (items env) (context env) (context w)) (accum env) (accum w)

noncomputable def payOne_machine : PolyComputes payOne :=
  let env := items_computes
  let q := pack_computes (after env items_computes) (after env context_computes) context_computes
  payments_machine q (after env accum_computes) accum_computes
end

/-! A single application to an active vertex suffices. For inactive vertices the corresponding equality follows directly from the definition of the ledger. -/

section
variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I} {y : I → V → ℚ}
    {key : I → Word} {l : List I} {rows env : Word} {P : Pivot V}

theorem payOne_eq (ok : Knows P env) (ready : Ready B y key l rows)
    (w : List (I × ℕ)) (s : Ledger V) {S : Finset V} (v : V) (hv : v ∈ S) :
    payOne (pack (pack env rows (listKey (duo key Nat.bits) w)) (node v) (row s v)) =
      row (s.post S (P.book (B.windows y)) w) v := by
  rw [row_post,ite_eq_left hv]
  dsimp only [payOne]
  simp only [items_pack,context_pack,accum_pack,payments,survives_eq ok ready,
    earns_eq ok ready,touches_eq ok ready,choose_bits,row,augment_eq]
end

/-! Update the whole ledger before dispatching any window child. This is a fixed polynomial machine on words and has no credit hypotheses. -/

section
noncomputable def charge (env rows ks z ledger names : Word) :=
  refresh payOne (pack env rows ks) (RadialBits.pool env z) ledger names

noncomputable def charge_machine {a b c d e f : Word → Word}
    (env : PolyComputes a) (rows : PolyComputes b) (ks : PolyComputes c)
    (z : PolyComputes d) (ledger : PolyComputes e) (names : PolyComputes f) :
    PolyComputes (fun w => charge (a w) (b w) (c w) (d w) (e w) (f w)) :=
  refresh_machine payOne_machine (pack_computes env rows ks) (RadialBits.pool_machine env z)
    ledger names

variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I} {y : I → V → ℚ}
    {key : I → Word} {l : List I} {rows env : Word} {P : Pivot V}

theorem charge_eq {G : Graph V} (full : G.verts = Finset.univ)
    (ok : Knows P env) (ready : Ready B y key l rows)
    (w : List (I × ℕ)) (s : Ledger V) (Z : Finset V) :
    charge env rows (listKey (duo key Nat.bits) w) (setKey node Z)
      (LabelBits.book G s) (setKey node G.verts) =
      LabelBits.book G (s.post (P.pool Z) (P.book (B.windows y)) w) := by
  rw [charge,RadialBits.pool_eq ok]
  refine refresh_eq full (fun v hv => payOne_eq ok ready w s v hv) ?_
  intro v hv
  rw [row_post,ite_eq_right hv]
end

end Polylog.Exact.CounterBits
