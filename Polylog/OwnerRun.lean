import Polylog.PassRun

/-! Repeatedly drop a leading old edge. The first window fixes the suffix. The original word gives enough time and space, even before proving that the route is legal. -/

namespace Polylog.Exact.OwnerBits
open Compile Work Fund Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open BinaryArithmetic (value value_bits)
open EventBits (owner digit route triple)
open ScaleInput (node)

section
def branch (d : Word) := discardPrefix (discardPrefix (discardPrefix d))

noncomputable def branch_machine : PolyComputes branch :=
  second (second discardPrefix_computes)

def skip (w : Word) :=
  if Agree.test (pairBits (branch (WordList.head w),Nat.bits 0)) then WordList.tail w else w

noncomputable def skip_machine : PolyComputes skip :=
  let key := after WordList.head_computes branch_machine
  (after (key.pair (const_computes (Nat.bits 0))) Agree.machine).cond
    WordList.tail_computes id_computes

theorem skip_eq (d : Digit) (a : Route) :
    skip (route (d :: a)) = if d.branch = 0 then route a else route (d :: a) := by
  change skip (WordList.cons (digit d) (route a)) = _
  simp only [skip,WordList.head_cons,WordList.tail_cons,branch,digit,triple,Digit.key,duo,
    discardPrefix_pairBits,Agree.pair,bits_injection.eq_iff,decide_eq_true_eq]
  split <;> rfl

theorem skip_length (w : Word) (i : ℕ) : (skip^[i] w).length ≤ w.length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    rw [skip]
    split
    · exact (WordList.tail_length _).trans (Nat.sub_le ..)
    · exact le_rfl

def trim (w : Word) := BoundedIteration.run skip (pack w w w)

noncomputable def trim_machine : PolyComputes trim :=
  let m := after (pack_computes id_computes id_computes id_computes)
    (BoundedIteration.run_computes skip_machine)
  m

theorem trim_eq (w : Word) : trim w = skip^[w.length] w :=
  BoundedIteration.run_eq _ _ _ _ (fun i _ => skip_length w i)
end

/-! Only the level, outer epoch and quotient of the nonzero branch tag are needed. The inner epoch is irrelevant to the supplier. -/

section
def key (p w : Word) :=
  let d := WordList.head w
  let level := extractPrefix d
  let outer := extractPrefix (discardPrefix d)
  let q := ((value (branch d) - 1) / value p).bits
  if decide (w = []) then [] else
    true :: pairBits (WordList.tail w,pairBits (level,pairBits (outer,q)))

noncomputable def key_machine {a b : Word → Word} (p : PolyComputes a) (w : PolyComputes b) :
    PolyComputes (fun x => key (a x) (b x)) := by
  let d := after w WordList.head_computes
  let t := after w WordList.tail_computes
  let n := after d branch_machine
  let q := NatOps.div (NatOps.sub n (const_computes (Nat.bits 1))) p
  let triple := (first d).pair ((first (second d)).pair q)
  let z := (after w isEmpty_computes).cond (const_computes [])
    (Compile.prepend true (t.pair triple))
  simpa only [key,value_bits] using z

theorem key_eq (A : Scale) (d : Digit) (a : Route) :
    key A.P.bits (route (d :: a)) =
      owner (some (a,d.level,d.outer,(d.branch-1)/A.P)) := by
  change key A.P.bits (WordList.cons (digit d) (route a)) = _
  simp only [key,WordList.head_cons,WordList.tail_cons,branch,
    digit,Digit.key,triple,duo,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,owner]
  rfl

theorem remaining (A : Scale) (a : Route) (n : ℕ) (enough : a.length ≤ n) :
    key A.P.bits (skip^[n] (route a)) = owner (Route.owner A a) := by
  induction a generalizing n with
  | nil =>
    have e : skip (route []) = route [] := by rfl
    rw [Function.iterate_fixed e]
    rfl
  | cons d a ih =>
    by_cases zero : d.branch = 0
    · cases n with
      | zero => simp at enough
      | succ n =>
        rw [Function.iterate_succ_apply,skip_eq,ite_eq_left zero,Route.owner,ite_eq_left zero]
        exact ih n (Nat.le_of_succ_le_succ enough)
    · have stay : skip (route (d::a)) = route (d::a) := by rw [skip_eq,ite_eq_right zero]
      rw [Function.iterate_fixed stay,Route.owner,ite_eq_right zero]
      exact key_eq A d a
end

/-! Compute the supplier directly from the graph and route, for arbitrary digits including repeated old calls. -/

section
noncomputable def supplier (b : ℕ) (g path : Word) :=
  let n := (Unary.count (vertices g)).length
  key (chooseScale n b).P.bits (trim path)

noncomputable def supplier_machine (b : ℕ) (hb : 0 < b) {u v : Word → Word}
    (g : PolyComputes u) (path : PolyComputes v) :
    PolyComputes (fun x => supplier b (u x) (v x)) :=
  let n := after (after g vertices_machine) Unary.count_machine
  key_machine (after n (SlotBits.slots b hb)) (after path trim_machine)

theorem supplier_eq {V : Type} [LinearOrder V] [Fintype V] (G : Graph V)
    [DecidableRel G.hard] (b : ℕ) (a : Route) :
    supplier b (graph node G) (route a) = owner (Route.owner (chooseScale G.verts.card b) a) := by
  rw [supplier,vertices_eq,setKey,listKey,Unary.count_eq,List.length_replicate,
    List.length_map,Finset.length_sort,trim_eq]
  apply remaining
  have n := WordList.length_le_encode (a.map digit)
  rw [List.length_map] at n
  exact n
end

end Polylog.Exact.OwnerBits
