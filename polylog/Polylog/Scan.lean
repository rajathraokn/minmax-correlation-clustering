import Polylog.Base

/-! One finite ordered pass. A successful result caches each value
for later retrieval. The first failing entry stops the pass. -/
namespace Polylog
variable {I X E : Type} [DecidableEq I]

def scan (fallback : X) (read : I → Except E X) : List I → Except E (I → X)
  | [] => .ok (fun _ => fallback)
  | i :: l =>
    match read i with
    | .error e => .error e
    | .ok x =>
      match scan fallback read l with
      | .error e => .error e
      | .ok f => .ok (fun j => if j = i then x else f j)

variable {fallback : X} {read : I → Except E X} {l : List I}

theorem scan_success {f : I → X} (h : scan fallback read l = .ok f) :
    ∀ i ∈ l, read i = .ok (f i) := by
  induction l generalizing f with
  | nil => simp
  | cons i l ih =>
    rw [scan] at h
    cases a : read i with
    | error e => simp [a] at h
    | ok x =>
      cases b : scan fallback read l with
      | error e => simp [a,b] at h
      | ok g =>
        simp only [a,b,Except.ok.injEq] at h
        subst f
        intro j hj
        by_cases eq : j = i
        · simp [eq,a]
        · simp only [eq,ite_false]
          exact ih b _ ((List.mem_cons.mp hj).resolve_left eq)

theorem scan_failed {e : E} (h : scan fallback read l = .error e) :
    ∃ i ∈ l, read i = .error e := by
  induction l with
  | nil => simp [scan] at h
  | cons i l ih =>
    rw [scan] at h
    cases a : read i with
    | error e' =>
      simp only [a,Except.error.injEq] at h
      subst e'
      exact ⟨i,List.mem_cons_self ..,a⟩
    | ok x =>
      cases b : scan fallback read l with
      | ok g => simp [a,b] at h
      | error e' =>
        simp only [a,b,Except.error.injEq] at h
        subst e'
        obtain ⟨j,hj,hf⟩ := ih b
        exact ⟨j,List.mem_cons_of_mem _ hj,hf⟩

end Polylog
