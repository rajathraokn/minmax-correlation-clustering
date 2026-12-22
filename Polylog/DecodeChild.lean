import Polylog.Uniform

/-! Evaluation on valid inputs. The existence proof is used only to
discharge propositions. The actual data are computed from the ticket,
the parent visit and the log. -/
namespace Polylog.Fund
open Work Shared Sheet Anchor
variable {V : Type} [LinearOrder V] [Fintype V] {A : Scale} {P : Plan V}

abbrev VisitAt (A : Scale) (P : Plan V) := Σ r : Request V, Visit A P r

namespace Sheet.Window
variable {D : Sheet V} {r : Request V} {h : D.Ready A r P} {j : ℕ}

omit [Fintype V] in
theorem unique {x y : Window h j} (c : x.center = y.center)
    (q : x.opponent.val = y.opponent.val) (w : x.index = y.index) : x = y := by
  cases x
  cases y
  simp only at c q w
  subst_vars
  congr 1
  exact Fin.ext q

end Sheet.Window

namespace Visit
variable {r : Request V} (u : Visit A P r) (L : EventLog V) (t : Ticket V)

def hasChild := ∃ s v, u.Child L t s v

variable {u L t}

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

set_option maxHeartbeats 600000 in
theorem Child.unique {s s' : Request V} {v : Visit A P s} {v' : Visit A P s'}
    {t' : Ticket V} (c : u.Child L t s v) (d : u.Child L t' s' v') (eq : t = t') :
    (⟨s,v⟩ : VisitAt A P) = ⟨s',v'⟩ := by
  cases c with
  | @old j a path yes ns =>
    cases d with
    | @old k a' path' yes' ns' =>
      cases Ticket.old.inj eq
      rfl
    | window => cases eq
  | @window j a x path yes ns =>
    cases d with
    | old => cases eq
    | @window k a' y path' yes' ns' =>
      obtain ⟨e,ec,eq',ew⟩ := Ticket.window.inj eq
      subst k
      have ex := Window.unique ec eq' ew
      subst y
      rfl

variable (u L)

def Allowed (j : ℕ) (c : V) (q w : ℕ) :=
  ∃ x : Window u.ready j, x.center = c ∧ x.opponent.val = q ∧ x.index = w

def decodeWindow (j : ℕ) (c : V) (q w : ℕ) (ok : u.Allowed j c q w) :
    Window u.ready j where
  center := c
  opponent := ⟨q,by
    obtain ⟨x,rfl,rfl,rfl⟩ := ok
    exact x.opponent.isLt⟩
  index := w
  enrolled := by obtain ⟨x,rfl,rfl,rfl⟩ := ok; exact x.enrolled
  size := by obtain ⟨x,rfl,rfl,rfl⟩ := ok; exact x.size
  slot := by obtain ⟨x,rfl,rfl,rfl⟩ := ok; exact x.slot

theorem allowed {j : ℕ} {c : V} {q w : ℕ} (p : u.hasChild L (.window j c q w)) :
    u.Allowed j c q w := by
  obtain ⟨_,_,ch⟩ := p
  generalize e : Ticket.window j c q w = t at ch
  cases ch with
  | old => cases e
  | window a x path yes ns =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Ticket.window.inj e
    exact ⟨x,rfl,rfl,rfl⟩

theorem windowFacts {j : ℕ} (x : Window u.ready j)
    (p : u.hasChild L (.window j x.center x.opponent.val x.index)) :
    ∃ a : u.data.active A r j,
      Paths u.ready ∧ success u.ready a ∧ ¬(x.need a).small := by
  obtain ⟨_,_,ch⟩ := p
  generalize e : Ticket.window j x.center x.opponent.val x.index = t at ch
  cases ch with
  | old => cases e
  | @window i act y path yes ns =>
    obtain ⟨e,ec,eq',ew⟩ := Ticket.window.inj e
    subst i
    have ex : x = y := Window.unique ec eq' ew
    exact ⟨act,path,yes,by rw [ex]; exact ns⟩

def descendAt (t : Ticket V) (p : u.hasChild L t) :
    {z : VisitAt A P // u.Child L t z.1 z.2} := by
  cases t with
  | old j =>
    have ok : ∃ a : u.data.active A r j,
        Paths u.ready ∧ success u.ready a ∧ ¬(oldNeed u.ready a).small := by
      obtain ⟨_,_,ch⟩ := p
      cases ch with
      | old a path yes ns => exact ⟨a,path,yes,ns⟩
    have act : u.data.active A r j := by obtain ⟨a,_⟩ := ok; exact a
    have cert : Paths u.ready ∧ success u.ready act ∧ ¬(oldNeed u.ready act).small := by
      obtain ⟨_,cert⟩ := ok
      exact cert
    exact ⟨⟨_,_⟩,.old act cert.1 cert.2.1 cert.2.2⟩
  | window j c q w =>
    let x := u.decodeWindow j c q w (u.allowed L p)
    have ok := u.windowFacts L x p
    have act : u.data.active A r j := by obtain ⟨a,_⟩ := ok; exact a
    have cert : Paths u.ready ∧ success u.ready act ∧ ¬(x.need act).small := by
      obtain ⟨_,cert⟩ := ok
      exact cert
    exact ⟨⟨_,_⟩,.window act x cert.1 cert.2.1 cert.2.2⟩

end Visit
end Polylog.Fund
