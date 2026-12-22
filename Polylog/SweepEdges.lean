import Polylog.SweepReads

namespace Polylog.Fund.Page
open Work Shared Finset
variable {V : Type} [DecidableEq V] [Fintype V] (D : Page V)

def cap (A : Scale) (n : ℕ) := A.H * (1+n^2*A.P)

theorem ticket_bound (A : Scale) (levels : D.T.m < A.H)
    (slots : ∀ j, D.T.active j → (D.A j).slots = A.P) :
    D.tickets.length ≤ cap A (Fintype.card V) := by
  let l := (List.range (D.T.m+1)).filter fun j => decide (D.T.active j)
  let c := 1+(Fintype.card V)^2*A.P
  have bound (j) (m : j ∈ l) : (D.ticketsAt j).length ≤ c := by
    have act := of_decide_eq_true (List.mem_filter.mp m).2
    have b := D.at_count j
    rw [slots j act] at b
    exact b.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_le_univ _) _)) _)
  have len : l.length ≤ A.H := by
    apply (List.length_filter_le _ _).trans
    rw [List.length_range]
    exact levels
  apply le_trans _ (Nat.mul_le_mul_right c len)
  change (l.flatMap D.ticketsAt).length ≤ l.length*c
  clear len
  generalize l = xs at *
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun i hi => bound i (List.mem_cons_of_mem _ hi))
      (bound j (List.mem_cons_self ..))

end Polylog.Fund.Page

namespace Polylog.Fund.Reader
open Shared Work
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

def calls : ℕ → Address V → Request V → ℕ
  | 0, _, _ => 1
  | n+1, a, r =>
    if r.small then 1 else
    match read a r with
    | .error _ => 1
    | .ok D => 1 + (D.tickets.map fun t => calls n (t::a) (D.request P t)).sum

theorem children_bound {α β : Type} (l : List α) (f : α → ℕ) (g : α → List β) (c : ℕ)
    (h : ∀ a ∈ l, f a ≤ 1 + (g a).length*c) :
    (l.map f).sum ≤ l.length + (l.flatMap g).length*c := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have hd := h a (List.mem_cons_self ..)
    have tl := ih fun i m => h i (List.mem_cons_of_mem _ m)
    rw [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append,
      Nat.add_mul]
    omega

variable {P read} {root : Request V} {c : ℕ}
theorem calls_bound (bound : ∀ a r, Reach P read root a r → ¬r.small →
    ∀ D, read a r = .ok D → D.tickets.length ≤ c)
    (n : ℕ) {a : Address V} {r : Request V} (path : Reach P read root a r) :
    calls P read n a r ≤ 1 + (sites P read n a r).length*c := by
  induction n generalizing a r with
  | zero => simp [calls,sites]
  | succ n ih =>
    rw [calls,sites]
    by_cases small : r.small
    · simp [small]
    rw [ite_eq_right small,ite_eq_right small]
    cases eq : read a r with
    | error => simp
    | ok D =>
      apply Nat.add_le_add_left
      rw [List.length_cons,Nat.succ_mul,add_comm]
      apply le_trans _ (Nat.add_le_add_right (bound a r path small D eq) _)
      exact children_bound D.tickets _ _ c fun t m => ih (.step path small eq m)

end Polylog.Fund.Reader

namespace Polylog.Fund.Compute
open Work Shared Sheet Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}
    (valid : Good G b k L) (q : query G b k L = some x)

include valid q
theorem page_size (a : Address V) (r : Request V)
    (path : Reach G b k L x a r) (large : ¬r.small) (D : Page V)
    (ok : Lookup.read (Lookup.pick G b k) L x a r = .ok D) :
    D.tickets.length ≤ Page.cap (chooseScale G.verts.card b) (Fintype.card V) := by
  obtain ⟨u,track⟩ := trackAt G b k L x valid q a r path large
  obtain ⟨w,hit,_⟩ := Lookup.picks track
  obtain ⟨f,rfl,tables⟩ := prepared w.ready (Lookup.prepared_of_read hit ok)
  apply Page.ticket_bound
  · have h := w.ready.align
    exact lt_of_le_of_lt (h.rem.symm.trans_le h.params.depth) h.params.params.levels
  · intro j live
    change (f j).slots = _
    rw [(tables j live).2]
    rfl

theorem sweep_calls (n : ℕ) :
    let A := chooseScale G.verts.card b
    let read := Lookup.read (Lookup.pick G b k) L x
    Reader.calls (Machine.plan G b k) read n [] (Store.root G b k x) ≤
      1 + 2*A.rootSize^(A.cost+2) * Page.cap A (Fintype.card V) := by
  exact (Reader.calls_bound (page_size valid q) n .start).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (sweep_reads valid q n)) _)

end Polylog.Fund.Compute
