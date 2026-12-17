import CorrelationClustering.AstraBitFrame

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Four unbounded stacks of bits. Transition tables have finite domains.
No instruction takes a function on tape contents. -/
inductive Edit where
  | stay
  | pop
  | push (bit : Bool)
  deriving Fintype

def edit : Edit → Tape → Tape
  | .stay, xs => xs
  | .pop, xs => xs.tail
  | .push b, xs => b :: xs

abbrev Four (α : Type) := α × α × α × α
abbrev Config (Q : Type) := Q × Four Tape
abbrev Table (Q : Type) [Fintype Q] :=
  Q → Four (Option Bool) → Option (Q × Four Edit)

variable {Q : Type} [Fintype Q]

/-- One step reads four tops, then changes control and makes at most
one unit edit per stack. No transition means halt. -/
def step (p : Table Q) (c : Config Q) : Option (Config Q) :=
  let (q,x,y,u,v) := c
  match p q (x.head?,y.head?,u.head?,v.head?) with
  | none => none
  | some (r,a,b,d,e) => some (r,edit a x,edit b y,edit d u,edit e v)

def drive (p : Table Q) : ℕ → Config Q → Option (Config Q)
  | 0, c => some c
  | k+1, c => (step p c).bind (drive p k)

def Stops (p : Table Q) (c d : Config Q) (k : ℕ) :=
  drive p k c = some d ∧ step p d = none

theorem drive_join (p : Table Q) {c d : Config Q} {i : ℕ}
    (h : drive p i c = some d) (j : ℕ) :
    drive p (i+j) c = drive p j d := by
  induction i generalizing c with
  | zero => simp [drive] at h; simp [h]
  | succ i ih =>
    rw [Nat.succ_add,drive]
    rw [drive] at h
    cases e : step p c with
    | none => simp [e] at h
    | some a => simp only [e,Option.bind_some] at h ⊢; exact ih h

#print axioms drive_join
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem stops_unique {Q : Type} [Fintype Q] {p : Table Q} {c d e : Config Q} {i j : ℕ}
    (h : Stops p c d i) (g : Stops p c e j) : i = j ∧ d = e := by
  have le {a b : Config Q} {k l : ℕ} (u : Stops p c a k) (v : Stops p c b l) : l ≤ k := by
    by_contra! f
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ l by omega)
    have z := v.1
    rw [show l = k+(t+1) by omega,drive_join p u.1,drive,u.2] at z
    contradiction
  have eq := Nat.le_antisymm (le g h) (le h g)
  subst j
  exact ⟨rfl,Option.some.inj (h.1.symm.trans g.1)⟩

#print axioms stops_unique
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
