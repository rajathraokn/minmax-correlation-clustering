import Polylog.OppRun
import Polylog.SlotsRun

/-! The ticket type is one bit. A window also carries its center and two local ranks. The fixed prefix distinguishes an old ticket at level zero from an empty word. -/

namespace Polylog.Exact.EmitBits
open Compile Work Fund Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node node_injective)
open WordList.Fold
open BinaryArithmetic (value value_bits)
attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

section
def wrap (j c q w : Word) := true :: pairBits (j,pairBits (c,pairBits (q,w)))

variable {V : Type} [LinearOrder V] [Fintype V]

def code : Ticket V → Word
  | .old j => false :: j.bits
  | .window j c q w => wrap j.bits (node c) q.bits w.bits

theorem code_injective : Function.Injective (code (V := V)) := by
  intro t u e
  cases t with
  | old j =>
    cases u with
    | old i => exact congrArg Ticket.old (bits_injection (List.cons.inj e).2)
    | window => exact (Bool.false_ne_true (List.cons.inj e).1).elim
  | window j c q w =>
    cases u with
    | old => exact (Bool.false_ne_true (List.cons.inj e).1.symm).elim
    | window i d p z =>
      obtain ⟨ji,rest⟩ := pair_injection (List.cons.inj e).2
      obtain ⟨cd,last⟩ := pair_injection rest
      obtain ⟨qp,wz⟩ := pair_injection last
      rw [bits_injection ji,node_injective cd,bits_injection qp,bits_injection wz]
end

/-! The query list is both the input sequence and the immutable context for computing the local rank of each entry. -/

section
def put (x : Word) :=
  let e := extractPrefix x
  wrap (items e) (context e) (accum e) (discardPrefix x)

noncomputable def put_machine : PolyComputes put :=
  let e := extractPrefix_computes
  prepend true ((after e items_computes).pair ((after e context_computes).pair
    ((after e accum_computes).pair discardPrefix_computes)))

noncomputable def issue (x : Word) :=
  let e := extractPrefix x
  let q := discardPrefix x
  let r := OppBits.rank (context e) q
  walk put (pack (items e) (extractPrefix q) r) (accum e)

noncomputable def issue_machine : PolyComputes issue :=
  let e := extractPrefix_computes
  let q := discardPrefix_computes
  let r := OppBits.rank_machine (after e context_computes) q
  walk_machine put_machine (pack_computes (after e items_computes) (first q) r) (after e accum_computes)

variable {V : Type} [LinearOrder V] [Fintype V] (F : Scene V) (T : Table V)

def names := listKey (duo node node) (OppBits.pairs F T)
def ranks := listKey Nat.bits (List.range (T.slots-8*T.H))

theorem issue_eq (nd : F.order.Nodup) (j : ℕ) {q : V × V} (mem : q ∈ OppBits.pairs F T) :
    issue (pairBits (pack j.bits (names F T) (ranks T),duo node node q)) =
      listKey code (IssueBits.block j F T q) := by
  simp only [issue,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,names,OppBits.rank_eq F T nd mem]
  conv_rhs => rw [IssueBits.block,IssueBits.serial,listKey,List.map_map]
  refine walk_eq (List.range (T.slots-8*T.H)) Nat.bits _ ?_
  intro w _
  simp only [put,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,duo,Function.comp_apply,code]
end

/-! A single pass over all query pairs emits the window tickets. The old ticket, if present, must precede every window in the list. -/

section
noncomputable def windows (j cs is : Word) := collect issue (pack j cs is) cs

noncomputable def windows_machine {a b d : Word → Word}
    (j : PolyComputes a) (cs : PolyComputes b) (is : PolyComputes d) :
    PolyComputes (fun x => windows (a x) (b x) (d x)) :=
  collect_machine issue_machine (pack_computes j cs is) cs

noncomputable def level (j m cs is : Word) :=
  let ws := windows j cs is
  if decide (value m ≤ value j) then ws else WordList.cons (false :: j) ws

noncomputable def level_machine {a b d e : Word → Word}
    (j : PolyComputes a) (m : PolyComputes b) (cs : PolyComputes d) (is : PolyComputes e) :
    PolyComputes (fun x => level (a x) (b x) (d x) (e x)) :=
  let ws := windows_machine j cs is
  (NatOps.le m j).cond ws (WordList.cons_computes (prepend false j) ws)

variable {V : Type} [LinearOrder V] [Fintype V] (F : Scene V) (T : Table V)

theorem windows_eq (nd : F.order.Nodup) (j : ℕ) :
    windows j.bits (names F T) (ranks T) =
      listKey code ((OppBits.pairs F T).flatMap (IssueBits.block j F T)) :=
  collect_eq (OppBits.pairs F T) (duo node node) code (IssueBits.block j F T)
    (fun _ mem => issue_eq F T nd j mem)

theorem level_eq {D : Page V} {P : Plan V} {r : Request V}
    (h : D.Matches P r) {j : ℕ} (a : D.T.active j) (nd : (D.T.F j).order.Nodup) :
    level j.bits D.T.m.bits (names (D.T.F j) (D.A j)) (ranks (D.A j)) =
      listKey code (D.ticketsAt j) := by
  rw [IssueBits.tickets_at h a nd]
  simp only [level,windows_eq _ _ nd,value_bits,decide_eq_true_eq,OppBits.pairs]
  by_cases lt : j < D.T.m
  · rw [ite_eq_left lt,ite_eq_right (Nat.not_le.mpr lt)]
    rfl
  · rw [ite_eq_right lt,ite_eq_left (Nat.le_of_not_gt lt)]
    rfl
end

/-! The existing joint templates determine the ordered pair table. Only the level, remaining depth and slot ranks are needed alongside those templates. -/

section
noncomputable def fromTemplates (j m ts rs : Word) :=
  level j m (walk SparseBits.name [] ts) rs

noncomputable def fromTemplates_machine {a b d e : Word → Word}
    (j : PolyComputes a) (m : PolyComputes b) (ts : PolyComputes d) (rs : PolyComputes e) :
    PolyComputes (fun x => fromTemplates (a x) (b x) (d x) (e x)) :=
  level_machine j m (walk_machine SparseBits.name_machine (const_computes []) ts) rs

attribute [local instance] FlatNet.formHard
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {B : ℚ}

theorem extract_names {F : Scene V} (T : Table V) (p : F.Valid G B) :
    walk SparseBits.name [] (EventBits.templates T p) = names F T := by
  have spec : EventBits.templates T p = listKey (QueryBits.question F) (OppBits.pairs F T) := by
    rw [OppBits.pairs,listKey,List.map_map]
    rfl
  rw [spec]
  refine walk_eq (OppBits.pairs F T) (QueryBits.question F) (duo node node) ?_
  intro q _
  rw [SparseBits.name,discardPrefix_pairBits,QueryBits.question,extractPrefix_pairBits]

theorem fromTemplates_eq {D : Page V} {P : Plan V} {r : Request V}
    (h : D.Matches P r) {j : ℕ} (a : D.T.active j) (nd : (D.T.F j).order.Nodup)
    (p : (D.T.F j).Valid G B) :
    fromTemplates j.bits r.m.bits (EventBits.templates (D.A j) p) (ranks (D.A j)) =
      listKey code (D.ticketsAt j) := by
  rw [fromTemplates,extract_names,h.depth,level_eq h a nd]
end

end Polylog.Exact.EmitBits
