import Polylog.ConsentRun

/-! Only the free branch consults all selected keys. On the other two branches the stored activity bit alone gives the result. -/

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
open Fund.Sheet Anchor
open CounterBits (fields fields_machine below below_machine across across_machine)
open ProbeBits (and_machine)
attribute [local irreducible] CounterBits.below CounterBits.across RadialBits.flagsAt

section
def resolve (flags : Word) (pass : Bool) :=
  if (accum flags).head?.getD false then pass else (context flags).head?.getD false

noncomputable def resolve_machine {a : Word → Word} {b : Word → Bool}
    (flags : PolyComputes a) (pass : PolyComputes (fun w => [b w])) :
    PolyComputes (fun w => [resolve (a w) (b w)]) := by
  let free := after (after flags accum_computes) head_computes
  let active := after (after flags context_computes) head_computes
  have eq : (fun w => [resolve (a w) (b w)]) = (fun w =>
      if (accum (a w)).head?.getD false then [b w] else [(context (a w)).head?.getD false]) := by
    funext w
    unfold resolve
    split <;> rfl
  rw [eq]
  exact free.cond pass active

theorem resolve_eq {V I : Type} [DecidableEq V] (P : Pivot V) (W : Windows V I)
    (w : List (I × ℕ)) (Z : Finset V) (cached : I × ℕ → V → Bool) (v : V) :
    resolve (RadialBits.signs P v) (w.all (WindowLogic.allow W Z cached v)) =
      WindowLogic.result P W w Z cached v := by
  cases mode : P.mode v <;> by_cases near : P.rad v < P.r/4 <;>
    simp [resolve,RadialBits.signs,context_pack,accum_pack,Pivot.active,Pivot.free,
      mode,near,WindowLogic.result]
end

/-! The local test is evaluated on all vertices. In particular it remains correct for a vertex already removed by a previous round. -/

section
noncomputable def passesSide (w : Word) :=
  let env := extractPrefix w
  let v := discardPrefix w
  let flags := RadialBits.flagsAt (items env) v
  resolve flags (everyRow perKey (pairBits (context env,v)) (accum env))

noncomputable def passesSide_machine : PolyComputes (fun w => [passesSide w]) :=
  let env := extractPrefix_computes
  let v := discardPrefix_computes
  let flags := RadialBits.flagsAt_machine (after env items_computes) v
  let pass := everyRow_machine perKey_machine ((after env context_computes).pair v)
    (after env accum_computes)
  resolve_machine flags pass

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {m : ℕ}
    {B : Bank V (Fin m)} {y : Fin m → V → ℚ} {rows env table : Word} {P : Pivot V}
    {out : Replay.Matched.Table (Fin m × ℕ) V}

theorem passesSide_eq (full : G.verts = Finset.univ) (ok : Knows P env)
    (ready : Ready B y ordinal (List.finRange m) rows) (labels : WindowRecorded G out table)
    (w : List (Fin m × ℕ)) (Z : Finset V) (order : List V) (v : V) :
    let ks := listKey (duo ordinal Nat.bits) w
    let r := replies env rows ks (setKey node Z) (listKey node order) table
    passesSide (pairBits (pack env r ks,node v)) =
      P.side (B.windows y) w Z
        (fun i => rep order (P.child (B.windows y) w Z i) (out.1 i)) v := by
  let saved := savedMiddle P (B.windows y) w Z order out.1
  dsimp only [passesSide]
  rw [extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,accum_pack,ok v]
  rw [everyRow_eq (duo ordinal Nat.bits) w (WindowLogic.allow (P.book (B.windows y)) Z saved v)
    (fun i _ => perKey_eq full ok ready labels w Z order i v),resolve_eq]
  exact congrFun (WindowLogic.side_book P (B.windows y) w Z order out.1 saved
    (fun _ _ _ _ => rfl)).symm v
end

/-! After the child batch returns, one filter gives the peeled side. The output ledger is copied directly from the last reply or the initial empty batch. -/

section
noncomputable def answerSide (names env rows ks z order table : Word) :=
  let r := replies env rows ks z order table
  pairBits (ProbeBits.sieve passesSide (pack env r ks) names,discardPrefix table)

noncomputable def answerSide_machine {a b c d e f g : Word → Word}
    (names : PolyComputes a) (env : PolyComputes b) (rows : PolyComputes c)
    (ks : PolyComputes d) (z : PolyComputes e) (order : PolyComputes f)
    (table : PolyComputes g) :
    PolyComputes (fun w => answerSide (a w) (b w) (c w) (d w) (e w) (f w) (g w)) :=
  let r := replies_machine env rows ks z order table
  (ProbeBits.sieve_machine passesSide_machine (pack_computes env r ks) names).pair (second table)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {m : ℕ}
    {B : Bank V (Fin m)} {y : Fin m → V → ℚ} {rows env table : Word} {P : Pivot V}
    {out : Replay.Matched.Table (Fin m × ℕ) V}

theorem answerSide_eq (full : G.verts = Finset.univ) (ok : Knows P env)
    (ready : Ready B y ordinal (List.finRange m) rows) (labels : WindowRecorded G out table)
    (w : List (Fin m × ℕ)) (Z : Finset V) (order : List V) :
    answerSide (setKey node G.verts) env rows (listKey (duo ordinal Nat.bits) w)
      (setKey node Z) (listKey node order) table =
    sideWord G (P.side (B.windows y) w Z
      (fun i => rep order (P.child (B.windows y) w Z i) (out.1 i)),out.2) := by
  dsimp only [answerSide,sideWord,flag,hits]
  rw [labels.1,full]
  refine congrArg (fun x => pairBits (x,book G out.2)) (ProbeBits.sieve_set node Finset.univ _ ?_)
  intro v _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,passesSide_eq full ok ready labels w Z order v]
end

end Polylog.Exact.ReadBits
