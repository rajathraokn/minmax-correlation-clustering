import Polylog.BodyRun
import Polylog.FrontTrace

/-! Reuse the traversal job for the address, fuel and request. Only the current set and the starting ledger are added. No blueprint occurs in the solver. -/

namespace Polylog.Fund.Replay
open Finset Anchor Windows Shared
open Dialogue (Read Covers chain ret returned)
open Tally (Count Below Grows mass)

section
structure RequestJob (V : Type) where
  work : Front.Job V
  domain : Finset V
  book : Ledger V

variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

def zeroReply (s : Ledger V) : Answer V := (fun _ => 0,s)

def send (n : ℕ) (a : Address V) (D : Page V) : Follow (RequestJob V) V :=
  fun t U s => if U = ∅ ∨ t ∉ D.tickets then ret (zeroReply s)
               else Dialogue.ask ⟨Front.issue P n a D t,U,s⟩

def solveJob : RequestJob V → Parser (RequestJob V) V (Answer V)
  | ⟨⟨0,_,_⟩,_,s⟩ => ret (zeroReply s)
  | ⟨⟨n+1,a,r⟩,U,s⟩ =>
    if r.small then ret (zeroReply s) else
    match read a r with
    | .error _ => ret (zeroReply s)
    | .ok D => body P D (send P n a D) U s

def proper (root : Request V) (cap : Ledger V) (j : RequestJob V) (z : Answer V) :=
  Reader.Reach P read root j.work.path j.work.need ∧
  j.work.path.length + j.work.n = root.k ∧
  j.domain ⊆ P.G.verts ∧ j.domain.Nonempty ∧ Below z.2 cap ∧
  ∃ d, Reader.walk P read j.work.n j.work.path j.work.need = .ok d ∧
    Bare.run P d j.domain j.book = z

def context (root : Request V) (cap : Ledger V) : Model (RequestJob V) V :=
  ⟨solveJob P read,proper P read root cap,cap,P.G.verts⟩

variable {P read} {root : Request V} {cap : Ledger V}
    {j : RequestJob V} {x y : Answer V}

theorem unique_reply (hx : proper P read root cap j x) (hy : proper P read root cap j y) :
    x = y := by
  obtain ⟨d,h,e⟩ := hx.2.2.2.2.2
  obtain ⟨d',h',e'⟩ := hy.2.2.2.2.2
  rw [h] at h'
  cases h'
  exact e.symm.trans e'

theorem initial_below (h : proper P read root cap j x) :
    Below j.book cap := by
  obtain ⟨_,_,_,_,le,d,_,eq⟩ := h
  subst x
  exact (Tally.grows_run P d j.domain j.book).trans le

theorem labels_le (h : proper P read root cap j x) (v : V) :
    x.1 v ≤ P.G.verts.card := by
  obtain ⟨_,_,sub,_,_,d,_,eq⟩ := h
  subst x
  exact (Tally.run_label P d j.domain j.book v).trans (card_le_card sub)
end

/-! An empty child consumes no reply. A missing ticket selects the fallback leaf. Every other child has positive Tally.mass and pays one unit for its request. -/

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)
    (root : Request V) (cap : Ledger V)

def accounts (n : ℕ) (a : Address V) (r : Request V) (d : Blueprint V) :=
  ∀ (U : Finset V), U ⊆ P.G.verts → U.Nonempty → ∀ s : Ledger V,
    Below (Bare.run P d U s).2 cap →
      Dialogue.Covers (solveJob P read) (proper P read root cap)
        (solveJob P read ⟨⟨n,a,r⟩,U,s⟩) (Bare.run P d U s)
        (Tally.mass P.G.verts (Tally.count P d U) s - 1)

variable {P read root cap} {a : Address V} {r : Request V} {n : ℕ}

theorem send_ok (D : Page V) (f : Ticket V → Blueprint V)
    (reach : Reader.Reach P read root a r) (large : ¬r.small) (hit : read a r = .ok D)
    (depth : a.length + (n+1) = root.k)
    (scanOk : scan Blueprint.leaf
      (fun t => Reader.walk P read n (t::a) (D.request P t)) D.tickets = .ok f)
    (paid : ∀ t ∈ D.tickets, accounts P read root cap n (t::a) (D.request P t) (f t))
    (t : Ticket V) (U : Finset V) (sub : U ⊆ P.G.verts) :
    Meets (context P read root cap) (send P n a D t U)
      (Bare.run P (f t) U) (Tally.count P (f t) U) := by
  intro s le
  by_cases empty : U = ∅
  · subst U
    rw [send,ite_eq_left (.inl rfl),Tally.empty]
    exact returned _ _
  by_cases mem : t ∈ D.tickets
  · have ne := Finset.ne_empty_iff_nonempty.mp empty
    have ok : proper P read root cap ⟨Front.issue P n a D t,U,s⟩ (Bare.run P (f t) U s) :=
      ⟨.step reach large hit mem,by change (t::a).length + n = root.k; rw [List.length_cons]; omega,
        sub,ne,le,f t,scan_success scanOk t mem,rfl⟩
    have h := Dialogue.requested ok (paid t mem U sub ne s le)
    rw [Nat.sub_add_cancel (Tally.mass_pos P (f t) sub ne s)] at h
    rw [send,ite_eq_right (not_or.mpr ⟨empty,not_not.mpr mem⟩)]
    exact h
  · rw [send,ite_eq_left (.inr mem),Tally.fallback scanOk mem,Bare.run]
    exact returned _ _
end

/-! Induct on the traversal fuel. Only the successful abstract walk appears in the proof. The actual solver obtains a single page from the reader and consumes a list of replies. -/

section
variable {V E : Type} [DecidableEq V] {P : Plan V} {read : Reader V E}
    {root : Request V} {a : Address V} {r : Request V}

theorem accounted (cap : Ledger V) (n : ℕ) (reach : Reader.Reach P read root a r)
    (depth : a.length + n = root.k) :
    ∀ d, Reader.walk P read n a r = .ok d → accounts P read root cap n a r d := by
  induction n generalizing a r with
  | zero =>
    intro d success
    rw [Reader.walk] at success
    cases success
    intro U _ _ s _
    rw [solveJob,Bare.run]
    exact returned _ _
  | succ n ih =>
    rw [Reader.walk]
    split
    next small =>
      intro d success
      cases success
      intro U _ _ s _
      rw [solveJob,ite_eq_left small,Bare.run]
      exact returned _ _
    next large =>
      cases hit : read a r with
      | error => intro d h; contradiction
      | ok D =>
        dsimp only
        cases run : scan Blueprint.leaf (fun t => Reader.walk P read n (t::a) (D.request P t)) D.tickets with
        | error => intro d h; contradiction
        | ok f =>
          intro d success
          cases success
          have children (t) (mem : t ∈ D.tickets) :
              accounts P read root cap n (t::a) (D.request P t) (f t) :=
            ih (.step reach large hit mem) (by rw [List.length_cons]; omega)
              (f t) (scan_success run _ mem)
          intro U sub ne s le
          rw [solveJob,ite_eq_right large,hit]
          exact merge_ok P D (M := context P read root cap) rfl (send P n a D) f
            (send_ok D f reach large hit depth run children) sub ne s le
end

/-! The successful reference walk supplies all reachability and accounting hypotheses at the root. The final ledger is used only to certify the execution. -/

section
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)
    (root : Request V)

def beginJob : RequestJob V :=
  ⟨⟨root.k,[],root⟩,P.G.verts,Ledger.start⟩

def resultOf (d : Blueprint V) := Bare.run P d P.G.verts Ledger.start

variable {P read root} {d : Blueprint V}

theorem root_proper (ne : P.G.verts.Nonempty)
    (success : Reader.walk P read root.k [] root = .ok d) :
    proper P read root (resultOf P d).2 (beginJob P root) (resultOf P d) :=
  ⟨.start,Nat.zero_add _,Subset.refl _,ne,Below.refl _,d,success,rfl⟩

theorem root_covers (ne : P.G.verts.Nonempty)
    (success : Reader.walk P read root.k [] root = .ok d) :
    Dialogue.Covers (solveJob P read) (proper P read root (resultOf P d).2)
      (solveJob P read (beginJob P root)) (resultOf P d) (Tally.volume P d - 1) :=
  accounted (resultOf P d).2 root.k .start (Nat.zero_add _) d success P.G.verts
    (Subset.refl _) ne Ledger.start (Below.refl _)

theorem finish (ne : P.G.verts.Nonempty)
    (success : Reader.walk P read root.k [] root = .ok d) {t : ℕ}
    (time : 2 * (Tally.volume P d - 1) + 1 ≤ t) :
    (Dialogue.tick (solveJob P read))^[t] (Dialogue.start (beginJob P root)) =
      .inl (resultOf P d) :=
  Dialogue.clock (root_proper ne success) (root_covers ne success) time
end

end Polylog.Fund.Replay
