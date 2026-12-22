import Polylog.CellsRun

/-! A finite pass over a schedule only reads listed replies. Carry the reversed rows and the current ledger. The budget of a repeated index depends on the ledger when it is reached. -/

namespace Polylog.Fund.Replay
open Finset Anchor Windows Shared
open Dialogue (Read Covers chain ret returned)
open Tally (Count Below Grows mass)

section
abbrev Answer (V : Type) := (V → ℕ) × Ledger V
abbrev Parser (J V X : Type) := Read J (Answer V) X
abbrev Query (J V : Type) := Ledger V → Parser J V (Answer V)

structure Model (J V : Type) where
  localRun : J → Parser J V (Answer V)
  legal : J → Answer V → Prop
  bound : Ledger V
  verts : Finset V

variable {V J I : Type}

def Meets (M : Model J V) (q : Query J V) (g : Bare.Job V) (c : Count V) :=
  ∀ s, Below (g s).2 M.bound →
    Dialogue.Covers M.localRun M.legal (q s) (g s) (Tally.mass M.verts c s)

def rows (q : I → Query J V) : List I → Bare.Buffer I V → Parser J V (Bare.Buffer I V)
  | [], b => ret b
  | i::l, b => chain (q i b.2) (fun a => rows q l ((i,a.1)::b.1,a.2))

variable [DecidableEq I] {M : Model J V} {q : I → Query J V} {g : I → Bare.Job V}
    {c : I → Count V}

theorem rows_ok (growth : ∀ i, Grows (g i)) (ok : ∀ i, Meets M (q i) (g i) (c i))
    (l : List I) (b : Bare.Buffer I V) (cap : Below (Bare.collect g l b.2).2 M.bound) :
    Dialogue.Covers M.localRun M.legal (rows q l b) (l.foldl (Bare.push g) b)
      (Tally.mass M.verts (Tally.batch g c l) b.2) := by
  induction l generalizing b with
  | nil => exact returned _ _
  | cons i l ih =>
    have step := Tally.grows_collect g growth l (g i b.2).2
    have head := ok i b.2 (step.trans cap)
    rw [rows,List.foldl_cons,Tally.mass_batch]
    exact head.then_do (k := fun a => rows q l ((i,a.1)::b.1,a.2)) (ih (Bare.push g b i) cap)
end

/-! Use the existing reverse-buffer lookup theorem for both old and fresh children. The first occurrence wins, even with repeated indices. -/

section
variable {V J I : Type} [DecidableEq I]

def gather (q : I → Query J V) (l : List I) (s : Ledger V) :=
  Dialogue.convert Bare.fetch (rows q l ([],s))

theorem gather_ok {M : Model J V} {q : I → Query J V} {g : I → Bare.Job V}
    {c : I → Count V} (growth : ∀ i, Grows (g i)) (ok : ∀ i, Meets M (q i) (g i) (c i))
    (l : List I) (s : Ledger V) (cap : Below (Bare.collect g l s).2 M.bound) :
    Dialogue.Covers M.localRun M.legal (gather q l s) (Bare.collect g l s)
      (Tally.mass M.verts (Tally.batch g c l) s) := by
  have h := (rows_ok growth ok l ([],s) cap).map Bare.fetch
  rw [Bare.table_eq] at h
  exact h
end

end Polylog.Fund.Replay
