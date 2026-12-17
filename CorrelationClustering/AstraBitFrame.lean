import CorrelationClustering.AstraVertexRun

namespace CorrelationClustering.Astra.Exec.Bits
variable {α β : Type*}

abbrev Tape := List Bool

/-- Enough information to recover a single field and the untouched suffix. -/
def Prefix (f : α → Tape) (P : α → Prop) : Prop :=
  ∀ x y, P x → P y → ∀ u v : Tape, f x ++ u = f y ++ v → x = y ∧ u = v

def field (w x : ℕ) : Tape :=
  match w with
  | 0 => []
  | k+1 => decide (x%2 = 1) :: field k (x/2)

theorem field_length (w x : ℕ) : (field w x).length = w := by
  induction w generalizing x <;> simp [field, *]

theorem field_prefix (w : ℕ) : Prefix (field w) (fun x => x < 2^w) := by
  induction w with
  | zero =>
    intro x y hx hy u v h
    rw [pow_zero] at hx hy
    exact ⟨by omega,h⟩
  | succ w ih =>
    intro x y hx hy u v h
    rw [pow_succ] at hx hy
    simp only [field,List.cons_append,List.cons.injEq,decide_eq_decide] at h
    obtain ⟨q,t⟩ := ih (x/2) (y/2) (by omega) (by omega) u v h.2
    exact ⟨by omega,t⟩

def framed (f : α → Tape) : List α → Tape
  | [] => [false]
  | x::xs => true :: (f x ++ framed f xs)

theorem framed_prefix {f : α → Tape} {P : α → Prop} (ok : Prefix f P) :
    Prefix (framed f) (fun xs => ∀ x ∈ xs, P x) := by
  intro xs
  induction xs with
  | nil => intro ys _ _ u v h; cases ys <;> simp_all [framed]
  | cons x xs ih =>
    intro ys a b u v h
    cases ys with
    | nil => simp [framed] at h
    | cons y ys =>
      simp only [framed,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at h
      obtain ⟨eq,e⟩ := ok x y (a x List.mem_cons_self) (b y List.mem_cons_self) _ _ h
      obtain ⟨same,t⟩ := ih ys (fun i l => a i (List.mem_cons_of_mem _ l))
        (fun i l => b i (List.mem_cons_of_mem _ l)) u v e
      exact ⟨by rw [eq,same],t⟩

theorem framed_length (f : α → Tape) (xs : List α) (w : ℕ) (h : ∀ i ∈ xs, (f i).length ≤ w) :
    (framed f xs).length ≤ xs.length*(1+w)+1 := by
  induction xs with
  | nil => simp [framed]
  | cons x xs ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun i l => h i (List.mem_cons_of_mem _ l))
    simp only [framed,List.length_cons,List.length_append,Nat.succ_mul]
    omega

def joinFields (f : α → Tape) (g : β → Tape) (p : α × β) := f p.1 ++ g p.2

theorem join_prefix {f : α → Tape} {P : α → Prop} {g : β → Tape} {Q : β → Prop}
    (a : Prefix f P) (b : Prefix g Q) :
    Prefix (joinFields f g) (fun p => P p.1 ∧ Q p.2) := by
  intro x y hx hy u v h
  simp only [joinFields,List.append_assoc] at h
  obtain ⟨l,r⟩ := a _ _ hx.1 hy.1 _ _ h
  obtain ⟨s,t⟩ := b _ _ hx.2 hy.2 u v r
  exact ⟨Prod.ext l s,t⟩

#print axioms field_prefix
#print axioms framed_prefix
end CorrelationClustering.Astra.Exec.Bits
