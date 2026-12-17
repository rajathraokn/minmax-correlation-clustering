import CorrelationClustering.AstraIndexWriter

namespace CorrelationClustering.Astra.Exec.Bits.Read
variable {α β γ : Type*}

abbrev Reader (α : Type*) := ℕ → Tape → Option (α × Tape) × ℕ

/-- The shared fuel bounds nesting and list descent. It is never
recomputed by rescanning a suffix. -/
def Reads (enc : α → Tape) (P : α → Prop) (read : Reader α) : Prop :=
  ∀ x, P x → ∀ k, (enc x).length ≤ k → ∀ s,
    (read k (enc x ++ s)).1 = some (x,s) ∧ (read k (enc x ++ s)).2 + 2 ≤ 16*(enc x).length

def both (u : Reader α) (v : Reader β) (pack : α → β → γ) : Reader γ := fun k s =>
  let a := u k s
  match a.1 with
  | none => (none,a.2+1)
  | some (x,t) =>
    let b := v k t
    (b.1.map (fun p => (pack x p.1,p.2)),a.2+b.2+2)

variable {f : α → Tape} {g : β → Tape} {u : Reader α} {v : Reader β}
  {P : α → Prop} {Q : β → Prop}

theorem Reads.combine (a : Reads f P u) (b : Reads g Q v)
    (enc : γ → Tape) (R : γ → Prop) (pack : α → β → γ)
    (split : ∀ z, R z → ∃ x y, P x ∧ Q y ∧ pack x y = z ∧ enc z = f x ++ g y) :
    Reads enc R (both u v pack) := by
  intro z hz k hk s
  obtain ⟨x,y,hx,hy,e,ee⟩ := split z hz
  rw [ee,List.length_append] at hk
  obtain ⟨l,cl⟩ := a x hx k (by omega) (g y ++ s)
  obtain ⟨r,cr⟩ := b y hy k (by omega) s
  simp only [ee,List.append_assoc,List.length_append,both,l,r,Option.map_some,e]
  exact ⟨trivial,by omega⟩

theorem Reads.pair (a : Reads f P u) (b : Reads g Q v) :
    Reads (joinFields f g) (fun p => P p.1 ∧ Q p.2) (both u v Prod.mk) :=
  a.combine b _ _ _ (fun z hz => ⟨z.1,z.2,hz.1,hz.2,rfl,rfl⟩)

def many (u : Reader α) : Reader (List α)
  | _, [] => (none,1)
  | _, false::s => (some ([],s),1)
  | 0, true::_ => (none,1)
  | k+1, true::s =>
    let a := u k s
    match a.1 with
    | none => (none,a.2+2)
    | some (x,t) =>
      let b := many u k t
      (b.1.map (fun p => (x::p.1,p.2)),a.2+b.2+4)

theorem Reads.many (a : Reads f P u) :
    Reads (framed f) (fun xs => ∀ x ∈ xs, P x) (Read.many u) := by
  intro xs
  induction xs with
  | nil => intro _ k _ s; cases k <;> simp [framed,Read.many]
  | cons x xs ih =>
    intro h k len s
    simp only [framed,List.length_cons,List.length_append] at len
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨l,cl⟩ := a x (h x List.mem_cons_self) k (by omega) (framed f xs ++ s)
      obtain ⟨r,cr⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) k (by omega) s
      simp only [framed,List.cons_append,List.append_assoc,Read.many,l,r,Option.map_some,
        List.length_cons,List.length_append]
      exact ⟨trivial,by omega⟩

#print axioms Reads.combine
#print axioms Reads.many
end CorrelationClustering.Astra.Exec.Bits.Read
