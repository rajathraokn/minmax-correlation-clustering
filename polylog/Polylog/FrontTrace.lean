import Polylog.SweepEdges
import Polylog.LogDriver

/-! During a retry only the first fault matters. Expand a page into a list of pending requests, preserving the original ticket order. No partial blueprint is kept. -/

namespace Polylog.Fund.Front
open Work Shared

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

def failure {α β : Type} : Except α β → Option α
  | .error e => some e
  | .ok _ => none

theorem failure_scan {I X : Type} [DecidableEq I] (x : X) (f : I → Except E X) (xs : List I) :
    failure (scan x f xs) = xs.findSome? (fun i => failure (f i)) := by
  induction xs with
  | nil => rfl
  | cons i l ih =>
    rw [scan,List.findSome?_cons,← ih]
    cases f i with
    | error => rfl
    | ok => cases scan x f l <;> rfl

structure Job (V : Type) where
  n : ℕ
  path : Address V
  need : Request V

abbrev State (V E : Type) := Except (Fault V E) (List (Job V))

def issue (n : ℕ) (a : Address V) (D : Page V) (t : Ticket V) : Job V :=
  ⟨n,t::a,D.request P t⟩

def expand : Job V → State V E
  | ⟨0,_,_⟩ => .ok []
  | ⟨n+1,a,r⟩ =>
    if r.small then .ok [] else
    match read a r with
    | .error e => .error ⟨a,r,e⟩
    | .ok D => .ok (D.tickets.map (issue P n a D))

def fault (j : Job V) := failure (Reader.walk P read j.n j.path j.need)

def answer : State V E → Option (Fault V E)
  | .error e => some e
  | .ok xs => xs.findSome? (fault P read)

theorem expand_answer (j : Job V) :
    answer P read (expand P read j) = fault P read j := by
  rcases j with ⟨(_ | n),a,r⟩
  · rfl
  change answer P read (expand P read ⟨n+1,a,r⟩) = failure (Reader.walk P read (n+1) a r)
  rw [expand,Reader.walk]
  by_cases small : r.small
  · rw [ite_eq_left small,ite_eq_left small]
    rfl
  rw [ite_eq_right small,ite_eq_right small]
  cases read a r with
  | error => rfl
  | ok D =>
    let f (t : Ticket V) := Reader.walk P read n (t::a) (D.request P t)
    have h := failure_scan Blueprint.leaf f D.tickets
    rw [answer,List.findSome?_map]
    change D.tickets.findSome? (fun t => failure (f t)) =
      failure (match scan Blueprint.leaf f D.tickets with
        | .error e => .error e
        | .ok g => .ok (D.merge g))
    rw [← h]
    cases scan Blueprint.leaf f D.tickets <;> rfl
end

/-! Each nonterminal step removes one call. A failure immediately discards all pending siblings, while the first fault is preserved. -/

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

def step : State V E → State V E
  | .error e => .error e
  | .ok [] => .ok []
  | .ok (j::qs) =>
    match expand P read j with
    | .error e => .error e
    | .ok ys => .ok (ys ++ qs)

theorem step_answer (s : State V E) :
    answer P read (step P read s) = answer P read s := by
  rcases s with e | (_ | ⟨j,qs⟩)
  · rfl
  · rfl
  change answer P read (step P read (.ok (j::qs))) = (j::qs).findSome? (fault P read)
  rw [step,List.findSome?_cons,← expand_answer]
  cases expand P read j with
  | error => rfl
  | ok ys =>
    simp only [answer,List.findSome?_append]
    cases ys.findSome? (fault P read) <;> rfl

def cost (j : Job V) := Reader.calls P read j.n j.path j.need

def left : State V E → ℕ
  | .error _ => 0
  | .ok xs => (xs.map (cost P read)).sum

theorem cost_pos (j : Job V) : 0 < cost P read j := by
  rcases j with ⟨(_ | n),a,r⟩
  · exact Nat.one_pos
  change 0 < Reader.calls P read (n+1) a r
  rw [Reader.calls]
  split
  · exact Nat.one_pos
  split
  · exact Nat.one_pos
  · exact Nat.add_pos_left Nat.one_pos _

theorem expand_cost (j : Job V) : cost P read j = 1 + left P read (expand P read j) := by
  rcases j with ⟨(_ | n),a,r⟩
  · rfl
  change Reader.calls P read (n+1) a r = _
  rw [Reader.calls,expand]
  by_cases small : r.small
  · rw [ite_eq_left small,ite_eq_left small]
    rfl
  rw [ite_eq_right small,ite_eq_right small]
  cases read a r with
  | error => rfl
  | ok D =>
    simp only [left,List.map_map]
    rfl
end

/-! The existing count of recursive calls pays for one stack pop per transition. The same count bounds the pending list throughout a sweep. -/

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

theorem step_left (s : State V E) :
    left P read (step P read s) ≤ left P read s - 1 := by
  rcases s with e | (_ | ⟨j,qs⟩)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  change left P read (step P read (.ok (j::qs))) ≤ ((j::qs).map (cost P read)).sum - 1
  rw [step,List.map_cons,List.sum_cons,expand_cost P read j]
  cases expand P read j with
  | error => exact Nat.zero_le _
  | ok ys =>
    simp only [left,List.map_append,List.sum_append]
    omega

def pending : State V E → List (Job V)
  | .error _ => []
  | .ok l => l

theorem pending_le (s : State V E) :
    (pending s).length ≤ left P read s := by
  cases s with
  | error => exact le_rfl
  | ok l =>
    change l.length ≤ (l.map (cost P read)).sum
    induction l with
    | nil => exact le_rfl
    | cons j l ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons,add_comm]
      exact Nat.add_le_add (cost_pos P read j) ih

theorem advance (n : ℕ) (s : State V E) :
    let t := (step P read)^[n] s
    answer P read t = answer P read s ∧ left P read t ≤ left P read s - n := by
  induction n generalizing s with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    dsimp only
    rw [Function.iterate_succ_apply]
    obtain ⟨eq,h⟩ := ih (step P read s)
    refine ⟨eq.trans (step_answer P read s),?_⟩
    have := step_left P read s
    omega

theorem finish {s : State V E} {n : ℕ} (h : left P read s ≤ n) :
    let t := (step P read)^[n] s
    pending t = [] ∧ failure t = answer P read s := by
  let t := (step P read)^[n] s
  obtain ⟨eq,le⟩ := advance P read n s
  have empty : pending t = [] := by
    have len : (pending t).length ≤ left P read s - n := (pending_le P read t).trans le
    exact List.length_eq_zero_iff.mp (by omega)
  refine ⟨empty,Eq.trans ?_ eq⟩
  change failure t = answer P read t
  revert empty
  cases t with
  | error => exact fun _ => rfl
  | ok l =>
    intro empty
    change l = [] at empty
    rw [empty]
    rfl
end

/-! Every pending address is reachable. Remaining depth is determined by the address length, so it need not be encoded separately. -/

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

variable (root : Request V) (depth : ℕ)

def valid (s : State V E) :=
  ∀ j ∈ pending s, Reader.Reach P read root j.path j.need ∧ j.path.length + j.n = depth

theorem expand_valid (j : Job V) (reach : Reader.Reach P read root j.path j.need)
    (len : j.path.length + j.n = depth) :
    valid P read root depth (expand P read j) := by
  rcases j with ⟨(_ | n),a,r⟩
  · intro j hj
    exact False.elim (List.not_mem_nil hj)
  change Reader.Reach P read root a r at reach
  change a.length + (n+1) = depth at len
  rw [expand]
  by_cases small : r.small
  · rw [ite_eq_left small]
    intro j hj
    exact False.elim (List.not_mem_nil hj)
  rw [ite_eq_right small]
  cases eq : read a r with
  | error =>
    intro j hj
    exact False.elim (List.not_mem_nil hj)
  | ok D =>
    intro k hk
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hk
    refine ⟨Reader.Reach.step reach small eq mt,?_⟩
    change (t::a).length + n = depth
    rw [List.length_cons]
    omega

theorem step_valid (s : State V E) (ok : valid P read root depth s) :
    valid P read root depth (step P read s) := by
  rcases s with e | (_ | ⟨j,qs⟩)
  · exact ok
  · exact ok
  obtain ⟨path,len⟩ := ok j (List.mem_cons_self ..)
  have tail := expand_valid P read root depth j path len
  rw [step]
  cases e : expand P read j with
  | error =>
    intro k hk
    exact False.elim (List.not_mem_nil hk)
  | ok ys =>
    rw [e] at tail
    intro k hk
    rcases List.mem_append.mp hk with hy|hq
    · exact tail k hy
    · exact ok k (List.mem_cons_of_mem _ hq)

theorem advance_valid (s : State V E) (ok : valid P read root depth s) (n : ℕ) :
    valid P read root depth ((step P read)^[n] s) := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_valid P read root depth _ ih
end

/-! An overestimate of the call count suffices. Finished states remain unchanged for every additional step. -/

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

def start (r : Request V) : State V E := .ok [⟨r.k,[],r⟩]

theorem start_valid (r : Request V) :
    valid P read r r.k (start r) := by
  intro j hj
  change j ∈ [⟨r.k,[],r⟩] at hj
  obtain rfl := List.mem_singleton.mp hj
  exact ⟨Reader.Reach.start,Nat.zero_add _⟩

theorem start_left (r : Request V) :
    left P read (start r) = Reader.calls P read r.k [] r := by
  simp only [start,left,List.map_singleton,List.sum_singleton,cost]

theorem start_answer (r : Request V) :
    answer P read (start r) = failure (Reader.walk P read r.k [] r) := by
  rw [start,answer,List.findSome?_cons,List.findSome?_nil]
  dsimp only [fault]
  cases failure (Reader.walk P read r.k [] r) <;> rfl

theorem sweep (r : Request V) {n : ℕ} (h : Reader.calls P read r.k [] r ≤ n) :
    let t := (step P read)^[n] (start r)
    pending t = [] ∧ failure t = failure (Reader.walk P read r.k [] r) := by
  have bound := (start_left P read r).le.trans h
  obtain ⟨empty,eq⟩ := finish P read bound
  exact ⟨empty,eq.trans (start_answer P read r)⟩

theorem sweep_prefix (r : Request V) (i : ℕ) :
    let t := (step P read)^[i] (start r)
    valid P read r r.k t ∧ (pending t).length ≤ Reader.calls P read r.k [] r - i := by
  refine ⟨advance_valid P read r r.k _ (start_valid P read r) i,?_⟩
  have h := (advance P read i (start r)).2
  rw [start_left] at h
  exact (pending_le P read _).trans h
end

/-! A reachable address determines both its request and remaining depth. Only addresses are needed in the pending list. -/

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

variable (root : Request V)

def restore : Address V → Request V
  | [] => root
  | t::ts =>
    let r := restore ts
    match read ts r with
    | .error _ => root
    | .ok D => D.request P t

theorem restore_eq {a : Address V} {r : Request V}
    (path : Reader.Reach P read root a r) :
    restore P read root a = r := by
  induction path with
  | start => rfl
  | step path large hit mem ih => simp only [restore,ih,hit]

def load (a : Address V) : Job V :=
  ⟨root.k-a.length,a,restore P read root a⟩

theorem load_eq {s : State V E} (h : valid P read root root.k s)
    (j : Job V) (m : j ∈ pending s) : load P read root j.path = j := by
  obtain ⟨p,len⟩ := h j m
  have e : root.k-j.path.length = j.n := by omega
  rw [load,e,restore_eq P read root p]

theorem stack_eq {s : State V E} (h : valid P read root root.k s) :
    ((pending s).map Job.path).map (load P read root) = pending s := by
  rw [List.map_map]
  exact (List.map_congr_left (l := pending s) (f := load P read root ∘ Job.path) (g := id)
    (fun j hj => load_eq P read root h j hj)).trans (List.map_id _)

theorem address_size {s : State V E} (h : valid P read root root.k s) :
    ((pending s).map fun j => j.path.length).sum ≤ (pending s).length * root.k := by
  have bound (j) (m : j ∈ pending s) : j.path.length ≤ root.k :=
    (Nat.le_add_right ..).trans_eq (h j m).2
  clear h
  generalize pending s = qs at bound ⊢
  induction qs with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun u m => bound u (List.mem_cons_of_mem _ m)))
      (bound j (List.mem_cons_self ..))
end

/-! Read just the head address and append the remaining stack unchanged. The output is the exact first fault, or an empty successful stack. -/

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

abbrev Thin (V E : Type) := Except (Fault V E) (List (Address V))

def thin : State V E → Thin V E
  | .error e => .error e
  | .ok xs => .ok (xs.map Job.path)

variable (root : Request V)

def pop : Thin V E → Thin V E
  | .error e => .error e
  | .ok [] => .ok []
  | .ok (a::as) =>
    match expand P read (load P read root a) with
    | .error e => .error e
    | .ok ys => .ok (ys.map Job.path ++ as)

theorem pop_eq (s : State V E) (h : valid P read root root.k s) :
    pop P read root (thin s) = thin (step P read s) := by
  rcases s with e | (_ | ⟨j,qs⟩)
  · rfl
  · rfl
  rw [thin,List.map_cons,pop,load_eq P read root h j (List.mem_cons_self ..),step]
  cases expand P read j with
  | error => rfl
  | ok ys => exact congrArg Except.ok (List.map_append (f := Job.path)).symm

def run (n : ℕ) := (pop P read root)^[n] (.ok [[]])

theorem run_eq (n : ℕ) :
    run P read root n = thin ((step P read)^[n] (start root)) := by
  unfold run
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact pop_eq P read root _ (sweep_prefix P read root n).1

def result : Option (Fault V E) → Thin V E
  | none => .ok []
  | some e => .error e

theorem run_result {n : ℕ} (h : Reader.calls P read root.k [] root ≤ n) :
    run P read root n = result (failure (Reader.walk P read root.k [] root)) := by
  obtain ⟨empty,eq⟩ := sweep P read root h
  rw [run_eq,← eq]
  generalize (step P read)^[n] (start root) = s at *
  cases s with
  | error => rfl
  | ok xs =>
    change xs = [] at empty
    rw [empty]
    rfl
end

/-! Instantiate the stack sweep with the existing journal reader and its call budget. Neither the fuel nor the storage estimate depends on which sibling fails first. -/

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

open Polylog.Units
attribute [local irreducible] Shared.LP.Model.run Reader.walk Lookup.pick

def limit (A : Scale) (n : ℕ) := 1 + 2*A.rootSize^(A.cost+2) * Page.cap A n

variable {W : Type} [LinearOrder W] [Fintype W] {G : Graph W} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog W} {x : RootPoint W} (good : Compute.Good G b k L)
    (q : Compute.query G b k L = some x)

theorem trace_result :
    let A := chooseScale G.verts.card b
    let r := Store.root G b k x
    let reader := Lookup.read (Lookup.pick G b k) L x
    run (Machine.plan G b k) reader r (limit A (Fintype.card W)) =
      result (failure (Compute.traceAt G b k L x good q).val) := by
  let r := Store.root G b k x
  have eq := (Compute.walkAt G b k L x good q r.k [] r .start).property
  exact (run_result _ _ r (Compute.sweep_calls good q r.k)).trans
    (congrArg (fun y => result (failure y)) eq)

include good q in
theorem trace_prefix (i : ℕ) :
    let A := chooseScale G.verts.card b
    let r := Store.root G b k x
    let reader := Lookup.read (Lookup.pick G b k) L x
    let s := (step (Machine.plan G b k) reader)^[i] (start r)
    let m := limit A (Fintype.card W) - i
    (pending s).length ≤ m ∧ ((pending s).map fun j => j.path.length).sum ≤ m*r.k ∧
    ∀ j ∈ pending s, Compute.Reach G b k L x j.path j.need := by
  let r := Store.root G b k x
  let reader := Lookup.read (Lookup.pick G b k) L x
  obtain ⟨ok,len⟩ := sweep_prefix (Machine.plan G b k) reader r i
  have bound := len.trans (Nat.sub_le_sub_right (Compute.sweep_calls good q r.k) i)
  exact ⟨bound,(address_size _ _ r ok).trans (Nat.mul_le_mul_right _ bound),
    fun j m => (ok j m).1⟩
end

end Polylog.Fund.Front
