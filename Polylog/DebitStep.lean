import Polylog.LimitMachine
import Polylog.TemplateSize

/-! Generate discounts and their row selectors in one bounded fold.
Each pass halves the remaining allowance, increments the address and
appends one choice of a negative rational or zero. -/
namespace Polylog.Exact.Votes.Debit
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold BinaryArithmetic
open UnitBox (Word)
open Fund.Packed Faces

def entry (i r : ℕ) := Layout.debit (i,r-r/2)
def frame (i r : ℕ) (ps : List Choice) := pack i.bits r.bits (cells ps)

def half (x : Word) := (value (context x)/2).bits
def amount (x : Word) := (value (context x) - value (half x)).bits
def negative (x : Word) := BinaryRational.negWords (BinaryRational.natWords (amount x))
def extra (x : Word) := WordList.cons (pack (items x) (negative x) (rational 0)) []
def advance (x : Word) :=
  pack (UnaryResources.inc (items x)) (half x) (accum x ++ extra x)
def one : Word → Word := advance ∘ accum

noncomputable def half_machine : PolyComputes half := by
  unfold half
  simpa only [value_bits] using NatOps.div context_computes (const_computes (Nat.bits 2))
noncomputable def amount_machine : PolyComputes amount :=
  NatOps.sub context_computes half_machine
noncomputable def negative_machine : PolyComputes negative :=
  (amount_machine.comp BinaryRational.natWords_computes).comp BinaryRational.negWords_computes
noncomputable def extra_machine : PolyComputes extra :=
  WordList.cons_computes (pack_computes items_computes negative_machine
    (const_computes (rational 0))) (const_computes [])
noncomputable def advance_machine : PolyComputes advance :=
  pack_computes (items_computes.comp UnaryResources.inc_computes) half_machine
    (accum_computes.append extra_machine)
noncomputable def one_machine : PolyComputes one := accum_computes.comp advance_machine

theorem advance_eq (i r : ℕ) (ps : List Choice) :
    advance (frame i r ps) = frame (i+1) (r/2) (ps++[entry i r]) := by
  simp only [advance,frame,UnaryResources.inc,items_pack,context_pack,accum_pack,
    half,extra,negative,amount,value_bits,BinaryRational.natWords_bits,
    BinaryRational.negWords_encode,cells,List.map_append,WordList.encode_append]
  rfl

def debits (i : ℕ) (ws : List ℕ) := (amounts ws i).map Layout.debit

theorem fold_eq (n i r : ℕ) (ps : List Choice) :
    ∃ t ≤ r, (blanks n).foldl (operation one []) (frame i r ps) =
      frame (i+n) t (ps ++ debits i (discounts n r)) := by
  induction n generalizing i r ps with
  | zero => exact ⟨r,le_rfl,by simp [blanks,debits,amounts,discounts]⟩
  | succ n ih =>
    obtain ⟨t,le,eq⟩ := ih (i+1) (r/2) (ps++[entry i r])
    refine ⟨t,by omega,?_⟩
    have e : blanks (n+1) = [] :: blanks n := List.replicate_succ
    have st : operation one [] (frame i r ps) [] = advance (frame i r ps) :=
      congrArg advance (accum_pack [] [] (frame i r ps))
    rw [e,List.foldl_cons,st,advance_eq,eq,discounts,List.append_assoc,
      show i+1+n = i+(n+1) by omega]
    rfl

end Polylog.Exact.Votes.Debit
