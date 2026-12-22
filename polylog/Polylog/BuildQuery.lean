import Polylog.FixedInput

namespace Polylog.Exact.Votes.Layout
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Fund.Packed WordList.Fold

def pre : Word → Word := items ∘ extractPrefix
def rest : Word → Word := accum ∘ extractPrefix
def rowArg (x : Word) := pairBits (discardPrefix x,context (extractPrefix x))
def costArg (x : Word) := pairBits (discardPrefix x,accum (rest x))
def terms (x : Word) := WordList.cons (items (rest x)) (pick (costArg x))
noncomputable def lastRow (x : Word) := pairBits (context (rest x),Numeric.sumWords (terms x))
noncomputable def prepare (x : Word) :=
  pre x ++ pick (rowArg x) ++ WordList.cons (lastRow x) []

attribute [local irreducible] pick Numeric.sumWords

noncomputable def pre_machine : PolyComputes pre := extractPrefix_computes.comp items_computes
noncomputable def rest_machine : PolyComputes rest := extractPrefix_computes.comp accum_computes

noncomputable def row_machine : PolyComputes rowArg :=
  discardPrefix_computes.pair (extractPrefix_computes.comp context_computes)

noncomputable def cost_machine : PolyComputes costArg :=
  discardPrefix_computes.pair (rest_machine.comp accum_computes)

noncomputable def terms_machine : PolyComputes terms :=
  WordList.cons_computes (h := items ∘ rest) (t := pick ∘ costArg)
    (rest_machine.comp items_computes) (cost_machine.comp pick_machine)

noncomputable def last_machine : PolyComputes lastRow :=
  (rest_machine.comp context_computes).pair (terms_machine.comp Numeric.sum_machine)

noncomputable def prepare_machine : PolyComputes prepare :=
  (pre_machine.append (g := pick ∘ rowArg) (row_machine.comp pick_machine)).append
    (WordList.cons_computes last_machine (const_computes []))

theorem terms_eq (p : Layout) (bs : List Bool) :
    terms (p.askInput bs) = Numeric.scalars ((p.cap:ℚ) :: p.amounts.map (delta bs)) := by
  simp only [terms,costArg,rest,askInput,encode,Function.comp_apply,extractPrefix_pairBits,
    discardPrefix_pairBits,accum_pack,items_pack,debits]
  rfl

theorem last_eq (p : Layout) (bs : List Bool) :
    lastRow (p.askInput bs) = pairBits (p.price,rational (p.due bs)) := by
  rw [lastRow,terms_eq,Numeric.sum_correct,List.sum_cons]
  simp only [rest,Function.comp_apply,askInput,encode,extractPrefix_pairBits,
    accum_pack,context_pack,due]

theorem prepare_eq (p : Layout) (bs : List Bool) :
    prepare (p.askInput bs) = p.query bs := by
  rw [prepare,last_eq]
  simp only [pre,rowArg,Function.comp_apply,askInput,encode,extractPrefix_pairBits,
    discardPrefix_pairBits,items_pack,context_pack,pick_eq,query]

end Polylog.Exact.Votes.Layout
