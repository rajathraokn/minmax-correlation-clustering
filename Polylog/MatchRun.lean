import Polylog.ShellRun

/-! Pair active keys with replies in chronological order. The first matching label wins, even with repeated keys. The last paired reply alone determines the new ledger. -/

namespace Polylog.Fund.Replay.Matched
open Dialogue (Read ask chain ret)
open Bare (Row write)
open Tally (Below)

section
variable {V I J : Type}

abbrev Table (I V : Type) := (I → V → ℕ) × Ledger V

def lastBook (s : Ledger V) (pairs : List (I × Answer V)) :=
  (pairs.getLast?.map (fun row => row.2.2)).getD s

theorem last_cons (s : Ledger V) (i : I) (a : Answer V) (pairs : List (I × Answer V)) :
    lastBook s ((i,a)::pairs) = lastBook a.2 pairs := by
  simp only [lastBook,List.getLast?_cons]
  cases pairs.getLast? <;> rfl

variable [DecidableEq I]

def lookup : List (I × Answer V) → I → V → ℕ
  | [] => fun _ _ => 0
  | (i,a)::l => write (lookup l) (i,a.1)

theorem inactive {i : I} (l : List I) (h : List (Answer V)) (absent : i ∉ l) :
    lookup (l.zip h) i = fun _ => 0 := by
  induction l generalizing h with
  | nil => rfl
  | cons j l ih =>
    cases h with
    | nil => rfl
    | cons a h =>
      have ne : i ≠ j := by rintro rfl; exact absent (List.mem_cons_self ..)
      simp only [List.zip_cons_cons,lookup,write,ne,ite_false]
      exact ih h (fun m => absent (List.mem_cons_of_mem _ m))

def report (request : I → Ledger V → J) (l : List I) (s : Ledger V)
    (b : List (Row I V)) (h : List (Answer V)) : Except J (Table I V × List (Answer V)) :=
  let z := l.zip h
  let t := lastBook s z
  match l.drop h.length with
  | [] => .ok ((b.foldl write (lookup z),t),h.drop l.length)
  | i::_ => .error (request i t)
end

/-! Both lists are consumed together. Dropping a key without reading an answer is safe when it cannot occur anywhere in the retained keys. -/

section
variable {V I J : Type} [DecidableEq I] (request : I → Ledger V → J)
    (i : I) (l : List I) (s : Ledger V) (b : List (Row I V))

theorem skip (h : List (Answer V)) (absent : i ∉ l) :
    report request l s ((i,fun _ => 0)::b) h = report request l s b h := by
  have eq : write (lookup (l.zip h)) (i,fun _ => 0) = lookup (l.zip h) := by
    funext j
    by_cases same : j = i
    · subst j
      simp only [write,ite_true,inactive l h absent]
    · simp [write,same]
  unfold report
  dsimp only
  cases l.drop h.length <;> simp only [List.foldl_cons,eq]

theorem next_reply (a : Answer V) (h : List (Answer V)) :
    report request (i::l) s b (a::h) =
      report request l a.2 ((i,a.1)::b) h := by
  simp only [report,List.zip_cons_cons,last_cons,List.length_cons,List.drop_succ_cons]
  cases l.drop h.length <;> rfl

theorem missing :
    report request (i::l) s b [] = .error (request i s) := by
  simp only [report,List.zip_nil_right,List.length_nil,List.drop_zero,lastBook,List.getLast?_nil]
  rfl
end

/-! The entire gather, including the first unanswered request, can be computed without a stateful loop. No invariant on the supplied tape is needed for this identity. -/

section
variable {V I J : Type} [DecidableEq I] {q : I → Query J V}
    {active : I → Bool} {request : I → Ledger V → J}

def Simple (q : I → Query J V) (active : I → Bool) (request : I → Ledger V → J) :=
  ∀ i s, q i s = if active i then ask (request i s) else ret (zeroReply s)

theorem Simple.rows_eq (rule : Simple q active request) (l : List I) (s : Ledger V)
    (b : List (Row I V)) (h : List (Answer V)) :
    Dialogue.convert Bare.fetch (rows q l (b,s)) h =
      report request (l.filter active) s b h := by
  induction l generalizing s b h with
  | nil =>
    simp only [List.filter_nil,report,List.zip_nil_left,List.drop_nil,List.length_nil,List.drop_zero]
    rfl
  | cons i l ih =>
    by_cases yes : active i = true
    · rw [rows,rule i s,ite_eq_left yes,List.filter_cons_of_pos yes]
      cases h with
      | nil =>
        rw [missing]
        rfl
      | cons a h =>
        rw [next_reply]
        exact ih a.2 ((i,a.1)::b) h
    · rw [rows,rule i s,ite_eq_right yes,List.filter_cons_of_neg yes]
      have absent : i ∉ l.filter active := fun m => yes (List.mem_filter.mp m).2
      exact (ih s ((i,fun _ => 0)::b) h).trans (skip request i _ s b h absent)

theorem Simple.gather_eq (rule : Simple q active request) (l : List I) (s : Ledger V)
    (h : List (Answer V)) :
    gather q l s h = report request (l.filter active) s [] h :=
  rule.rows_eq l s [] h

omit [DecidableEq I] in
theorem simple_send [DecidableEq V] (P : Plan V) (n : ℕ) (a : Address V) (D : Page V)
    (ticket : I → Ticket V) (domain : I → Finset V) :
    Simple (fun i => send P n a D (ticket i) (domain i))
      (fun i => decide (¬(domain i = ∅ ∨ ticket i ∉ D.tickets)))
      (fun i s => ⟨Front.issue P n a D (ticket i),domain i,s⟩) := by
  intro i s
  by_cases skip : domain i = ∅ ∨ ticket i ∉ D.tickets <;> simp [send,skip]
end

end Polylog.Fund.Replay.Matched
