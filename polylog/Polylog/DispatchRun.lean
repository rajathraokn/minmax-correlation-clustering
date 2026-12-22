import Polylog.ReplyTableRun

/-! Only nonempty domains with issued tickets consume a reply. This test precedes every call of the descriptor builder. -/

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
open ScaleInput (node)
open ProbeBits (sieve sieve_eq sieve_machine)
open Fund.Sheet Anchor
open VisitBits (desc)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick Schedule.Source.prepare
attribute [local instance] OldBits.planHard

section
theorem set_empty {V : Type} [LinearOrder V] (f : V → Word) (U : Finset V) :
    setKey f U = [] ↔ U = ∅ := by
  constructor
  · intro h
    have le := WordList.length_le_encode (U.sort.map f)
    change (U.sort.map f).length ≤ (setKey f U).length at le
    rw [h,List.length_nil,List.length_map,Finset.length_sort] at le
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero le)
  · rintro rfl
    simp [setKey,listKey,WordList.encode]

noncomputable def eligible (tickets arg : Word) :=
  if decide (discardPrefix arg = []) then false
  else !(Agree.absent (pairBits (extractPrefix arg,tickets)))

noncomputable def eligible_machine {a b : Word → Word} (tickets : PolyComputes a)
    (arg : PolyComputes b) : PolyComputes (fun w => [eligible (a w) (b w)]) := by
  let missing := after ((first arg).pair tickets) Agree.absent_machine
  let m := FeeBits.not_machine missing
  let t := after (second arg) isEmpty_computes
  have eq : (fun w => [eligible (a w) (b w)]) =
      (fun w => if decide (discardPrefix (b w) = []) then [false]
        else [!(Agree.absent (pairBits (extractPrefix (b w),a w)))]) := by
    funext w
    unfold eligible
    split <;> rfl
  rw [eq]
  exact t.cond (const_computes [false]) m

theorem eligible_eq {V : Type} [LinearOrder V] [Fintype V] (D : Page V)
    (t : Ticket V) (U : Finset V) :
    eligible (listKey EmitBits.code D.tickets) (pairBits (EmitBits.code t,setKey node U)) =
      decide (¬(U = ∅ ∨ t ∉ D.tickets)) := by
  have missing : Agree.absent (pairBits (EmitBits.code t,listKey EmitBits.code D.tickets)) =
      decide (t ∉ D.tickets) := by
    apply Bool.eq_iff_iff.mpr
    rw [JointBits.absent_key EmitBits.code EmitBits.code_injective,decide_eq_true_eq]
  rw [eligible,extractPrefix_pairBits,discardPrefix_pairBits,missing]
  by_cases empty : U = ∅
  · simp [empty,set_empty]
  · by_cases mem : t ∈ D.tickets <;> simp [empty,mem,set_empty]
end

/-! The common environment contains the parent task, batch parameters and the page ticket list. Compute only a ticket and a domain during filtering. A full subtask is needed only for a missing reply. -/

section
def detail (make : Word → Word) (env key : Word) :=
  make (pairBits (context env,key))

noncomputable def detail_machine {f a b : Word → Word} (m : PolyComputes f)
    (e : PolyComputes a) (k : PolyComputes b) :
    PolyComputes (fun w => detail f (a w) (b w)) :=
  after ((after e context_computes).pair k) m

noncomputable def keep (make : Word → Word) (w : Word) :=
  eligible (accum (extractPrefix w)) (detail make (extractPrefix w) (discardPrefix w))

noncomputable def keep_machine {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (fun w => [keep f w]) :=
  eligible_machine (after extractPrefix_computes accum_computes)
    (detail_machine m extractPrefix_computes discardPrefix_computes)

def forward (derive make : Word → Word) (w : Word) :=
  let env := items w
  let arg := detail make env (context w)
  pack (derive (pairBits (items env,extractPrefix arg))) (discardPrefix arg) (accum w)

noncomputable def forward_machine {d f : Word → Word} (u : PolyComputes d) (m : PolyComputes f) :
    PolyComputes (forward d f) :=
  let arg := detail_machine m items_computes context_computes
  let task := after ((after items_computes items_computes).pair (first arg)) u
  pack_computes task (second arg) accum_computes

noncomputable def dispatch (derive make : Word → Word) (env keys s tape : Word) :=
  relay (forward derive make) env (sieve (keep make) env keys) s tape

noncomputable def dispatch_machine {d f e a b c : Word → Word}
    (u : PolyComputes d) (m : PolyComputes f) (env : PolyComputes e)
    (keys : PolyComputes a) (s : PolyComputes b) (tape : PolyComputes c) :
    PolyComputes (fun w => dispatch d f (e w) (a w) (b w) (c w)) :=
  relay_machine (forward_machine u m) env (sieve_machine (keep_machine m) env keys) s tape
end

/-! Filtering preserves the exact order of the batch. The ticket producer needs to work only for keys actually listed. -/

section
variable {V I : Type} [LinearOrder V] [Fintype V] (D : Page V)
    (key : I → Word) (ticket : I → Ticket V) (domain : I → Finset V)
    (make : Word → Word) (parent param : Word) (l : List I)

def active (i : I) := decide (¬(domain i = ∅ ∨ ticket i ∉ D.tickets))

def environment (p q : Word) := pack p q (listKey EmitBits.code D.tickets)

def Supplies :=
  ∀ i ∈ l, make (pairBits (param,key i)) =
    pairBits (EmitBits.code (ticket i),setKey node (domain i))

theorem selected (ok : Supplies key ticket domain make param l) :
    sieve (keep make) (environment D parent param) (listKey key l) =
      listKey key (l.filter (active D ticket domain)) := by
  apply sieve_eq
  intro i hi
  rw [keep,discardPrefix_pairBits,extractPrefix_pairBits,detail,environment,
    context_pack,accum_pack,ok i hi]
  exact eligible_eq D (ticket i) (domain i)

theorem forward_eq (ok : Supplies key ticket domain make param l) (d : Word → Word)
    (i : I) (hi : i ∈ l) (s : Word) :
    forward d make (pack (environment D parent param) (key i) s) =
      pack (d (pairBits (parent,EmitBits.code (ticket i)))) (setKey node (domain i)) s := by
  simp only [forward,detail,environment,items_pack,context_pack,accum_pack,ok i hi,
    extractPrefix_pairBits,discardPrefix_pairBits]
end

end Polylog.Exact.ReadBits
