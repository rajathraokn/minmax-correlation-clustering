import Polylog.GridSolver

/-! A variable key is its natural block address followed by a tag
and, for a matrix entry, a pair of vertex identifiers. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith

theorem pair_injection {a b c d : Word} (h : pairBits (a,b) = pairBits (c,d)) :
    a = c ∧ b = d := by
  have l := congrArg extractPrefix h
  have r := congrArg discardPrefix h
  rw [extractPrefix_pairBits,extractPrefix_pairBits] at l
  rw [discardPrefix_pairBits,discardPrefix_pairBits] at r
  exact ⟨l,r⟩

theorem bits_injection : Function.Injective Nat.bits := by
  intro a b h
  simpa only [BinaryArithmetic.value_bits] using congrArg BinaryArithmetic.value h

def duo {A B : Type} (a : A → Word) (b : B → Word) (p : A × B) :=
  pairBits (a p.1,b p.2)

theorem duo_injection {A B : Type} {a : A → Word} {b : B → Word}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (duo a b) := by
  intro x y h
  obtain ⟨l,r⟩ := pair_injection h
  exact Prod.ext (ha l) (hb r)

variable {V : Type} (c : V → Word)

def varKey : Var V → Word
  | .mass i => pairBits (i.bits,[])
  | .entry i u v => pairBits (i.bits,true :: pairBits (c u,c v))

theorem varKey_injection (hc : Function.Injective c) : Function.Injective (varKey c) := by
  rintro (a|⟨a,u,v⟩) (b|⟨b,w,z⟩) h <;> simp only [varKey] at h
  · exact congrArg Var.mass (bits_injection (pair_injection h).1)
  · have := (pair_injection h).2; simp at this
  · have := (pair_injection h).2; simp at this
  · obtain ⟨idx,e⟩ := pair_injection h
    obtain ⟨l,r⟩ := pair_injection (List.cons.inj e).2
    rw [bits_injection idx,hc l,hc r]

def variableRow (w : Word) :=
  pairBits (WordList.cons (pairBits (w,BinaryRational.encode 1)) [],BinaryRational.encode 0)

noncomputable def variableRow_machine : PolyComputes variableRow :=
  (WordList.cons_computes (id_computes.pair (const_computes (BinaryRational.encode 1)))
    (const_computes [])).pair (const_computes _)

def mass (a : Word) := variableRow (pairBits (a,[]))
def entry (a p : Word) := variableRow (pairBits (a,true :: p))

noncomputable def mass_machine {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (fun x => mass (f x)) :=
  let proof := after (m.pair (const_computes [])) variableRow_machine
  proof

noncomputable def entry_machine {f g : Word → Word} (a : PolyComputes f) (p : PolyComputes g) :
    PolyComputes (fun x => entry (f x) (g x)) :=
  let proof := after (a.pair (prepend true p)) variableRow_machine
  proof

theorem mass_eq (i : ℕ) : mass i.bits = row (varKey c) (Aff.mass i) := rfl
theorem entry_eq (i : ℕ) (u v : V) :
    entry i.bits (pairBits (c u,c v)) = row (varKey c) (Aff.entry i u v) := rfl

end Polylog.Exact.Compile
