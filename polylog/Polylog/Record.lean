import Polylog.Reserve
import Polylog.Bundle
import Polylog.Play
import Polylog.Price

namespace Polylog.Fund
open Finset Windows Shared
variable {V : Type} [DecidableEq V]

/-- Frozen data at one call. The old children are evaluated before
the remaining-set loop, so their labels are reusable across pivots. -/
structure Record (V : Type) where
  U : Finset V
  d : Matrix V
  τ : ℚ
  m : ℕ
  tests : Finset Slot
  t : Slot → Matrix V
  old : List Slot
  X : Slot → Finset V
  target : Slot → ℚ
  jobs : Slot → Task V
  step : (Slot → V → ℕ) → Rounds.Step V (State V)

namespace Record
variable (D : Record V)
def charge := invoice D.U D.d D.tests D.t

def run : Task V := fun s =>
  let z := batch D.jobs D.old s
  loop (D.step z.1) D.U (add z.2 D.charge)

structure Ready (P : Plan V) : Prop where
  bundle : Bundle P D.U D.d D.tests D.t
  nodup : D.old.Nodup
  index : ∀ i ∈ D.old, i < D.m
  sub : ∀ i ∈ D.old, D.X i ⊆ D.U
  solved : ∀ i ∈ D.old, Contract P (D.jobs i) (oldCost D.m D.X i) (D.X i) D.d (D.target i)

structure Available (P : Plan V) (f : Slot → V → ℕ) (s : State V) : Prop where
  score : D.charge ≤ s.score
  old : ∀ i ∈ D.old, Partition P s (D.X i) D.d (D.target i) (f i)

def Plays (P : Plan V) :=
  ∀ (f : Slot → V → ℕ) (Z : Finset V), Z ⊆ D.U → Z.Nonempty →
    ∀ (s : State V) (a b : V → ℕ), D.Available P f s →
    Good P s (a + reserve Z 1) b → Round P a b Z D.d D.τ s (D.step f Z s)

variable {D} {P : Plan V}

theorem verify (ready : D.Ready P) (rounds : D.Plays P) :
    Contract P D.run (reserve D.U (2^D.m)) D.U D.d D.τ := by
  intro s a b h
  have cap := allocation ready.nodup ready.index ready.sub
  have fit (x : V → ℕ) :
      x + reserve D.U 1 + requests (oldCost D.m D.X) D.old ≤ x + reserve D.U (2^D.m) := by
    rw [add_assoc]
    exact fun u => Nat.add_le_add_left (cap u) _
  let z := batch D.jobs D.old s
  obtain ⟨mid,inc,part⟩ := batch_spec (d := fun _ => D.d) ready.solved
    (h.weaken (fit a) (fit b))
  obtain ⟨start,growth,charge⟩ := ready.bundle.valid.insert mid
  have help (Z) (sub : Z ⊆ D.U) (ne : Z.Nonempty) (t : State V)
      (le : (add z.2 D.charge).score ≤ t.score) (ok : Good P t (a + reserve Z 1) b) :
      Round P a b Z D.d D.τ t (D.step z.1 Z t) := by
    have e : z.2.score ≤ t.score := growth.trans le
    exact rounds z.1 Z sub ne t a b ⟨charge.trans le,fun i hi => (part i hi).grow e⟩ ok
  obtain ⟨last,inc',res⟩ := loop_spec (step := D.step z.1) start help
  exact ⟨last,inc.trans (growth.trans inc'),res⟩

end Record
end Polylog.Fund

