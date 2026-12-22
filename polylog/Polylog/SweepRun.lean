import Polylog.ExtentRun

/-! A failed stack is absorbing. Its first appearance is the output of one step on a bounded live stack. Reserve room for that single output without a separate size proof for a fault. -/

namespace Polylog.Exact.SweepBits
open Compile Work Fund Shared
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open Fund.Front (State Job expand pending failure step valid start)
open WordList.Fold
open StackBits (pop pop_machine encode)
open TaskBits (job fault)
open ScaleInput (bagBound)
open SizeBits (pairLimit)
attribute [local irreducible] LP.Model.run Reader.walk Lookup.pick

section
variable {f : Word → Word} (m : PolyComputes f)

noncomputable def reserve (w : Word) :=
  w ++ (PolynomialCounter.choose m.lengthPolynomial).word w

noncomputable def reserve_machine : PolyComputes (reserve m) :=
  id_computes.append (PolynomialCounter.choose m.lengthPolynomial).computes

theorem reserve_eq (w : Word) :
    (reserve m w).length = w.length + m.lengthPolynomial.eval w.length := by
  rw [reserve,List.length_append,PolynomialCounter.word_length]

theorem history_size (w init : Word) (first : init.head?.getD false = true)
    (stop : ∀ s : Word, s.head?.getD false = false → f s = s)
    (bound : ∀ i, (f^[i] init).head?.getD false = true → (f^[i] init).length ≤ w.length)
    (i : ℕ) : (f^[i] init).length ≤ (reserve m w).length := by
  rw [reserve_eq]
  induction i with
  | zero => exact (bound 0 first).trans (Nat.le_add_right ..)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    cases e : (f^[i] init).head?.getD false with
    | false => rw [stop _ e]; exact ih
    | true =>
      have le := polynomial_monotone m.lengthPolynomial (bound i e)
      exact ((m.length_bound _).trans le).trans (Nat.le_add_left ..)
end

/-! Allocate the extra storage from the fixed step machine, independently of the graph. The only required size input is an upper bound on the live stack. -/

section
variable {h : Word → Word} (m : PolyComputes h)

noncomputable def loop (w : Word) :=
  let slots := reserve (pop_machine m) (context w)
  BoundedIteration.run (pop h) (pack (items w) slots (accum w))

noncomputable def loop_machine : PolyComputes (loop m) :=
  let slots := after context_computes (reserve_machine (pop_machine m))
  let outer := after (pack_computes items_computes slots accum_computes)
    (BoundedIteration.run_computes (pop_machine m))
  outer

theorem loop_eq (clock slots init : Word) (first : init.head?.getD false = true)
    (bound : ∀ i, ((pop h)^[i] init).head?.getD false = true →
      ((pop h)^[i] init).length ≤ slots.length) :
    loop m (pack clock slots init) = (pop h)^[clock.length] init := by
  have stop (s : Word) (e : s.head?.getD false = false) : pop h s = s := by
    simp [pop,e]
  rw [loop,items_pack,context_pack,accum_pack]
  exact BoundedIteration.run_eq (pop h) clock (reserve (pop_machine m) slots) init
    (fun i _ => history_size (pop_machine m) slots init first stop bound i)
end

/-! A live stack uses one tag bit beyond the pending list bound. The fuel size at the root depends only on the vertex count and the fixed exponent parameter. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V) (x : RootPoint V)

def clockLimit := Front.limit (chooseScale G.verts.card b) (Fintype.card V)

def slotLimit :=
  let fuel := (Frame.first (chooseScale G.verts.card b)).k
  bagBound (clockLimit G b) (pairLimit (Nat.size fuel) (ExtentBits.size G b L)) + 1

noncomputable def init := encode (job G b k L x) (fault G b k L x) (start (Store.root G b k x))

variable {G b k L x}

theorem stack_size (good : Compute.Good G b k L) (full : G.verts = Finset.univ)
    (budget : k ≤ Units.hi G) (query : Compute.query G b k L = some x)
    {h : Word → Word}
    (sim : StackBits.Simulates (Machine.plan G b k) (Lookup.read (Lookup.pick G b k) L x)
      (job G b k L x) (fault G b k L x) h (Store.root G b k x))
    (i : ℕ) (live : ((pop h)^[i] (init G b k L x)).head?.getD false = true) :
    ((pop h)^[i] (init G b k L x)).length ≤ slotLimit G b L := by
  let r := Store.root G b k x
  let P := Machine.plan G b k
  let read := Lookup.read (Lookup.pick G b k) L x
  let s := (step P read)^[i] (start r)
  have size := ExtentBits.pending_size good full budget query i
  have n : Reader.calls P read r.k [] r - i ≤ clockLimit G b :=
    (Nat.sub_le ..).trans (Compute.sweep_calls good query r.k)
  have short : (listKey (job G b k L x) (pending s)).length ≤
      bagBound (clockLimit G b) (pairLimit (Nat.size r.k) (ExtentBits.size G b L)) :=
    size.trans (Nat.mul_le_mul_right _ n)
  have eq : (pop h)^[i] (init G b k L x) = encode (job G b k L x) (fault G b k L x) s :=
    StackBits.iterate_eq P read _ _ h r sim i
  rw [eq] at live ⊢
  cases e : s with
  | error => rw [e] at live; contradiction
  | ok ys => rw [e] at short; exact Nat.succ_le_succ short
end

/-! A single polynomial machine handles every reached journal. Given unary clock and storage bounds and an encoded initial job it returns the first fault or the successful termination flag. -/

section
theorem uniform_sweep (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V},
      G.verts = Finset.univ → ∀ good : Compute.Good G b k L, k ≤ Units.hi G →
      ∀ query : Compute.query G b k L = some x, ∀ clock slots : Word,
      clockLimit G b ≤ clock.length → slotLimit G b L ≤ slots.length →
      run (pack clock slots (init G b k L x)) =
        StackBits.result (fault G b k L x)
          (failure (Compute.traceAt G b k L x good query).val) := by
  obtain ⟨h,⟨m⟩,ok⟩ := HandleBits.uniform_handler b hb
  refine ⟨loop m,⟨loop_machine m⟩,?_⟩
  intro V ord ft G rel k L x full good budget query clock slots time space
  let r := Store.root G b k x
  let P := Machine.plan G b k
  let read := Lookup.read (Lookup.pick G b k) L x
  have sim := ok full good query
  have limit : Reader.calls P read r.k [] r ≤ clock.length :=
    (Compute.sweep_calls good query r.k).trans time
  have eq := (Compute.walkAt G b k L x good query r.k [] r .start).property
  rw [loop_eq m clock slots _ rfl
    (fun i live => (stack_size good full budget query sim i live).trans space)]
  exact (StackBits.run_eq P read _ _ h r sim limit).trans
    (congrArg (fun y => StackBits.result (fault G b k L x) (failure y)) eq)
end

end Polylog.Exact.SweepBits
