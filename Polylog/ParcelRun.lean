import Polylog.SurvivorRun

/-! The local key is already the binary pair of opponent ordinal and strip ordinal. A new ticket just adds a level, a center, and the leading tag. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node)
open Anchor (opponents)
open DialBits (Ready ordinal ordinal_injective)
open RadialBits (Knows)
open CounterBits (domainAt domainAt_machine domainAt_eq commonData commonData_machine)
open Windows (Pivot)
open Padded (Bank)
open Replay.Matched (lastBook)
open LabelBits (answer book)
open VisitBits (desc)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick Schedule.Source.prepare
attribute [local instance] OldBits.planHard

section
def newCode (j c k : Word) := true :: pairBits (j,pairBits (c,k))

noncomputable def newCode_machine {a b d : Word → Word}
    (j : PolyComputes a) (c : PolyComputes b) (k : PolyComputes d) :
    PolyComputes (fun w => newCode (a w) (b w) (d w)) :=
  Compile.prepend true (j.pair (c.pair k))

def newTicket {V : Type} {m : ℕ} (j : ℕ) (c : V) (a : Fin m × ℕ) : Ticket V :=
  .window j c a.1.val a.2

theorem newCode_eq {V : Type} [LinearOrder V] [Fintype V] {m : ℕ}
    (j : ℕ) (c : V) (a : Fin m × ℕ) :
    newCode j.bits (node c) (duo ordinal Nat.bits a) = EmitBits.code (newTicket j c a) := rfl

theorem key_injective {m : ℕ} :
    Function.Injective (duo (ordinal (n := m)) Nat.bits) :=
  duo_injection ordinal_injective bits_injection
end

/-! Combine the chosen ticket with the corresponding domain. The common filter is computed before this key is inspected. -/

section
noncomputable def makeWindow (w : Word) :=
  let env := extractPrefix w
  let k := discardPrefix w
  pairBits (newCode (items env) (context env) k,domainAt (accum env) k)

noncomputable def makeWindow_machine : PolyComputes makeWindow :=
  let e := extractPrefix_computes
  let k := discardPrefix_computes
  let ticket := newCode_machine (after e items_computes) (after e context_computes) k
  ticket.pair (domainAt_machine (after e accum_computes) k)

theorem supplies_window {V : Type} [LinearOrder V] [Fintype V] {m : ℕ}
    {B : Bank V (Fin m)} {y : Fin m → V → ℚ} {rows env : Word} {P : Pivot V}
    (ok : Knows P env) (ready : Ready B y ordinal (List.finRange m) rows)
    (j : ℕ) (c : V) (w : List (Fin m × ℕ)) (Z : Finset V) :
    Supplies (duo ordinal Nat.bits) (newTicket j c) (P.child (B.windows y) w Z)
      makeWindow (pack j.bits (node c)
        (commonData env rows (listKey (duo ordinal Nat.bits) w) (setKey node Z))) w := by
  intro i _
  dsimp only [makeWindow]
  rw [extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,accum_pack,
    newCode_eq,domainAt_eq ok ready]
end

/-! Send a batch of new jobs through the same procedure as the old levels. Use the already charged ledger for the first job. -/

section
noncomputable def newBatch (b : ℕ) (d : Word → Word)
    (parent j c env rows ks z ledger tape : Word) :=
  let param := pack j c (commonData env rows ks z)
  dispatch d makeWindow (prepare b parent param) ks ledger tape

noncomputable def newBatch_machine (b : ℕ) (hb : 0 < b)
    {d p i u e f k z l t : Word → Word} (m : PolyComputes d)
    (parent : PolyComputes p) (j : PolyComputes i) (c : PolyComputes u)
    (env : PolyComputes e) (rows : PolyComputes f) (ks : PolyComputes k)
    (Z : PolyComputes z) (ledger : PolyComputes l) (tape : PolyComputes t) :
    PolyComputes (fun w => newBatch b d (p w) (i w) (u w) (e w) (f w) (k w) (z w) (l w) (t w)) :=
  let param := pack_computes j c (commonData_machine env rows ks Z)
  dispatch_machine m makeWindow_machine (prepare_machine b hb parent param) ks ledger tape

def WindowRecorded {V : Type} [LinearOrder V] {m : ℕ}
    (G : Graph V) (x : Replay.Matched.Table (Fin m × ℕ) V) (w : Word) :=
  discardPrefix w = book G x.2 ∧ ∀ i : Fin m × ℕ, readVector (duo ordinal Nat.bits i) w =
    LabelBits.vector G (x.1 i)

theorem tableRecorded {V : Type} [LinearOrder V] {m : ℕ}
    (G : Graph V) (s : Ledger V) (z : List ((Fin m × ℕ) × Replay.Answer V)) :
    WindowRecorded G (Replay.Matched.lookup z,lastBook s z) (tableWord G (duo ordinal Nat.bits) s z) :=
  ⟨ledger_eq G _ s z,fun i => read_eq G _ key_injective i s z⟩
end

end Polylog.Exact.ReadBits
