import Polylog.PlayRun

/-! One stack frame stores only the job and its finished replies. Returning from a child resumes the parent by replaying the local computation, without reevaluating any child. The certificate counts exactly two transitions per new demand. -/

namespace Polylog.Fund.Dialogue

section
variable {J A : Type}

abbrev Frame (J A : Type) := J × List A
abbrev State (J A : Type) := Sum A (List (Frame J A))

def deliver (a : A) : List (Frame J A) → State J A
  | [] => .inl a
  | (j,h)::l => .inr ((j,h ++ [a])::l)

def tick (F : J → Read J A A) : State J A → State J A
  | .inl a => .inl a
  | .inr [] => .inr []
  | .inr ((j,h)::l) =>
    match F j h with
    | .error k => .inr ((k,[])::(j,h)::l)
    | .ok (a,_) => deliver a l

variable (F : J → Read J A A) (legal : J → A → Prop)

inductive History (j : J) : List A → Prop
  | nil : History j []
  | snoc {h k a} : History j h → F j h = .error k → legal k a → History j (h ++ [a])

inductive Ready : State J A → A → ℕ → Prop
  | last {a} : Ready (.inl a) a 0
  | frame {j h a l z n m} (ok : legal j a) (prev : History F legal j h)
      (here : Paid F legal (fun t => F j (h ++ t)) a n)
      (next : Ready (deliver a l) z m) : Ready (.inr ((j,h)::l)) z (2*n+1+m)

variable {F legal} {s : State J A} {z : A} {n : ℕ}

theorem Ready.advance (p : Ready F legal s z n) :
    Ready F legal (tick F s) z (n-1) := by
  cases p with
  | last => exact .last
  | @frame j h a l z n m ok prev here next =>
    cases here with
    | done eq =>
      have e : F j h = .ok (a,[]) := by simpa only [List.append_nil] using eq []
      rw [tick,e,show 2*0+1+m-1=m by omega]
      exact next
    | @demand _ _ _ k b u v req legalChild child rest =>
      have e : F j h = .error k := by simpa only [List.append_nil] using req
      rw [tick,e,show 2*(u+1+v)+1+m-1=2*u+1+(2*v+1+m) by omega]
      refine .frame legalChild .nil child (.frame ok (.snoc prev e legalChild) ?_ next)
      simpa only [List.append_assoc,List.singleton_append] using rest
end

/-! The remaining cost drops at every live state. Any longer clock preserves the final reply. -/

section
variable {J A : Type} {F : J → Read J A A} {legal : J → A → Prop}
    {s : State J A} {z : A} {n : ℕ}

theorem Ready.iterate (p : Ready F legal s z n) (i : ℕ) :
    Ready F legal ((tick F)^[i] s) z (n-i) := by
  induction i with
  | zero => exact p
  | succ i ih =>
    rw [Function.iterate_succ_apply',← Nat.sub_sub]
    exact ih.advance

theorem Ready.stopped (p : Ready F legal s z 0) : s = .inl z := by
  generalize e : (0 : ℕ) = n at p
  cases p with
  | last => rfl
  | frame => omega

def start (j : J) : State J A := .inr [(j,[])]

theorem initial {j : J} (ok : legal j z) (p : Paid F legal (F j) z n) :
    Ready F legal (start j) z (2*n+1) :=
  .frame (l := []) (m := 0) (z := z) ok .nil p .last

theorem clock {j : J} (ok : legal j z) (p : Covers F legal (F j) z n)
    {t : ℕ} (ht : 2*n+1 ≤ t) : (tick F)^[t] (start j) = .inl z := by
  obtain ⟨k,hk,h⟩ := p
  have final := (initial ok h).iterate t
  rw [Nat.sub_eq_zero_of_le (show 2*k+1 ≤ t by omega)] at final
  exact final.stopped
end

end Polylog.Fund.Dialogue
