import Polylog.MassRun

/-! A frame replays a local computation on completed replies. The first request past the end of the list determines the next child. The cost counts exactly the demands, including those below that child. -/

namespace Polylog.Fund.Dialogue

section
variable {J A X Y : Type}

abbrev Read (J A X : Type) := List A → Except J (X × List A)

def ret (x : X) : Read J A X := fun t => .ok (x,t)

def chain (r : Read J A X) (k : X → Read J A Y) : Read J A Y := fun t =>
  match r t with
  | .error j => .error j
  | .ok (x,l) => k x l

def ask (j : J) : Read J A A
  | [] => .error j
  | a::l => .ok (a,l)

inductive Paid (F : J → Read J A A) (legal : J → A → Prop) :
    {X : Type} → Read J A X → X → ℕ → Prop
  | done {X : Type} {r : Read J A X} {x : X} (eq : ∀ l, r l = .ok (x,l)) :
      Paid F legal r x 0
  | demand {X : Type} {r : Read J A X} {x : X} {j : J} {a : A} {u v : ℕ}
      (req : r [] = .error j) (ok : legal j a) (child : Paid F legal (F j) a u)
      (rest : Paid F legal (fun l => r (a::l)) x v) :
      Paid F legal r x (u+1+v)

variable {F : J → Read J A A} {legal : J → A → Prop} {r : Read J A X} {x : X} {n : ℕ}

theorem Paid.chain_rule (h : Paid F legal r x n) :
    ∀ {Y : Type} {k : X → Read J A Y} {y : Y} {m : ℕ},
      Paid F legal (k x) y m → Paid F legal (chain r k) y (n+m) := by
  induction h with
  | @done X r x eq =>
    intro Y k y m hk
    have e : chain r k = k x := by
      funext t
      simp only [chain,eq]
    rw [e,Nat.zero_add]
    exact hk
  | @demand X r x j a u v req ok child _ _ ih =>
    intro Y k y m hk
    rw [Nat.add_assoc (u+1) v m]
    refine .demand ?_ ok child (ih hk)
    simp only [chain,req]
end

/-! Upper bounds compose at the particular answer received. No uniformity over answers the child cannot return is needed. -/

section
variable {J A X Y : Type} {F : J → Read J A A} {legal : J → A → Prop}
    {r : Read J A X} {x : X} {n m : ℕ}

def Covers (F : J → Read J A A) (legal : J → A → Prop) (r : Read J A X) (x : X) (n : ℕ) :=
  ∃ k ≤ n, Paid F legal r x k

theorem Covers.relax (h : Covers F legal r x n) (le : n ≤ m) : Covers F legal r x m := by
  obtain ⟨k,hk,p⟩ := h
  exact ⟨k,hk.trans le,p⟩

theorem returned (x : X) (n : ℕ) : Covers F legal (ret x) x n :=
  ⟨0,Nat.zero_le _,.done (fun _ => rfl)⟩

theorem Covers.then_do (h : Covers F legal r x n) {k : X → Read J A Y} {y : Y}
    (hk : Covers F legal (k x) y m) : Covers F legal (chain r k) y (n+m) := by
  obtain ⟨u,hu,p⟩ := h
  obtain ⟨v,hv,q⟩ := hk
  exact ⟨u+v,Nat.add_le_add hu hv,p.chain_rule q⟩

def convert (f : X → Y) (r : Read J A X) := chain r (fun x => ret (f x))

theorem Covers.map (h : Covers F legal r x n) (f : X → Y) :
    Covers F legal (convert f r) (f x) n :=
  h.then_do (k := fun z => ret (f z)) (returned _ 0)

theorem requested {j : J} {a : A} (ok : legal j a) (h : Covers F legal (F j) a n) :
    Covers F legal (ask j) a (n+1) := by
  obtain ⟨u,hu,p⟩ := h
  exact ⟨u+1+0,Nat.succ_le_succ hu,.demand rfl ok p (.done (fun _ => rfl))⟩
end

end Polylog.Fund.Dialogue
