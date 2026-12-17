import CorrelationClustering.AstraBitFrame

namespace CorrelationClustering.Astra.Exec.Bits
variable {α β : Type*}

abbrev Writer (α : Type*) := α → Tape → Tape × ℕ

/-- Count emitted positions and allow one comparison position per output bit. -/
def Writes (f : α → Tape) (put : Writer α) : Prop :=
  ∀ x s, (put x s).1 = f x ++ s ∧ (put x s).2 ≤ 2*(f x).length

def writeField : ℕ → Writer ℕ
  | 0, _, s => (s,0)
  | w+1, x, s =>
    let z := writeField w (x/2) s
    (decide (x%2 = 1) :: z.1,z.2+1)

theorem writeField_eq (w x : ℕ) (s : Tape) :
    writeField w x s = (field w x ++ s,w) := by
  induction w generalizing x <;> simp [writeField,field, *]

def writePair (u : Writer α) (v : Writer β) : Writer (α × β) := fun x s =>
  let b := v x.2 s
  let a := u x.1 b.1
  (a.1,a.2+b.2)

def writeList (u : Writer α) : Writer (List α)
  | [], s => (false::s,1)
  | x::xs, s =>
    let b := writeList u xs s
    let a := u x b.1
    (true::a.1,a.2+b.2+1)

variable {f : α → Tape} {g : β → Tape} {u : Writer α} {v : Writer β}

theorem Writes.pair (a : Writes f u) (b : Writes g v) :
    Writes (joinFields f g) (writePair u v) := by
  intro x s
  simp only [writePair,joinFields,(b _ _).1,(a _ _).1,List.append_assoc,List.length_append,mul_add]
  exact ⟨trivial,Nat.add_le_add (a _ _).2 (b _ _).2⟩

theorem Writes.list (a : Writes f u) : Writes (framed f) (writeList u) := by
  intro xs s
  induction xs with
  | nil => simp [framed,writeList]
  | cons x xs ih =>
    simp only [writeList,framed,ih.1,(a _ _).1,List.cons_append,List.append_assoc,
      List.length_cons,List.length_append]
    have := (a x (framed f xs ++ s)).2
    exact ⟨trivial,by omega⟩

theorem Writes.pre (a : Writes f u) (h : β → α) :
    Writes (fun x => f (h x)) (fun x => u (h x)) := fun x => a (h x)

#print axioms Writes.list
#print axioms Writes.pair
end CorrelationClustering.Astra.Exec.Bits
