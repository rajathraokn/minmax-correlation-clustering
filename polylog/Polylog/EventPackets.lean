import Polylog.EventRank

/-! For one date, reconstruct all the packets at once from a common suffix and a list of fixed query templates. -/
namespace Polylog.Exact.EventBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open FlatNet (chunk fresh resize)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def fill (g y w ts : Word) :=
  walk restore (pack g y w) (JointBits.numbered ts)

noncomputable def fill_machine {a b d e : Word → Word}
    (g : PolyComputes a) (y : PolyComputes b) (w : PolyComputes d) (ts : PolyComputes e) :
    PolyComputes (fun x => fill (a x) (b x) (d x) (e x)) :=
  walk_machine restore_machine (pack_computes g y w) (after ts JointBits.numbered_machine)

variable {V I : Type} [LinearOrder V] [BEq I] [LawfulBEq I] (c : V → Word) (d : I → Word)
    (q : I → Shared.Query V) (order : List I)

theorem fill_eq (unique : order.Nodup) (a : Route) (j r : ℕ) (Y : Finset V) (l : EventLog V) (n i : ℕ)
    (time : n ≤ l.length) (T : I → Net V)
    (eq : ∀ u, T u = l.read (l.length-n+i) (some (a,j,r,order.idxOf u))) :
    fill (group a j r) (setKey c Y) (past (journal c l) n.bits i.bits)
      (listKey (template c d q) order) =
    listKey (fun u => pack (d u) (JointBits.question c (q u)) (chunk c Y (T u))) order := by
  rw [fill,label_eq order _ unique,past_eq]
  refine walk_eq order (fun u => pairBits (template c d q u,(order.idxOf u).bits))
    (fun u => pack (d u) (JointBits.question c (q u)) (chunk c Y (T u))) ?_
  intro u _
  rw [restore_eq c d q order a j r Y _ u,eq,EventLog.read,
    show l.length-(l.length-n+i) = n-i by omega]

end Polylog.Exact.EventBits
