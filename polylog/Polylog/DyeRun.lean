import Polylog.RowsRun

/-! The local solver passes one color buffer from round to round. The terminal bound on both counters applies to the actual intermediate reply by growth of the remaining rounds. -/

namespace Polylog.Fund.Replay
open Finset Anchor Windows Shared
open Dialogue (Read Covers chain ret returned)
open Tally (Count Below Grows mass)

section
variable {V J : Type}

abbrev Side (V : Type) := (V → Bool) × Ledger V
abbrev Move (J V : Type) := Finset V → Ledger V → Parser J V (Side V)

def colored (s : Bare.Colors V) (r : Side V) : Bare.Colors V :=
  ⟨Rounds.rest s.live r.1,r.2,s.count+1,
    fun v => s.seen v <|> if r.1 v then some s.count else none⟩

/-! The encoded buffer needs just one number per vertex. A label equal to the current count means that the vertex has not yet been hit. The final vector is already the output, including vertices outside the current set. -/

def stamped (s : Bare.Colors V) := ∀ v i, s.seen v = some i → i < s.count

def mark (i b : ℕ) (hit : Bool) := if b = i ∧ hit = false then i+1 else b

theorem fresh_stamp (U : Finset V) (s : Ledger V) : stamped (Bare.fresh U s) := by
  simp [stamped,Bare.fresh]

theorem colored_stamp {s : Bare.Colors V} (valid : stamped s) (a : Side V) :
    stamped (colored s a) := by
  intro v i hi
  cases e : s.seen v with
  | none =>
    cases h : a.1 v <;> simp [colored,e,h] at hi
    subst i
    exact Nat.lt_succ_self _
  | some j =>
    have eq : j = i := by simpa [colored,e] using hi
    subst i
    exact Nat.lt_succ_of_lt (valid v j e)

theorem mark_eq {s : Bare.Colors V} (valid : stamped s) (a : Side V) (v : V) :
    mark s.count ((Bare.output s).1 v) (a.1 v) = (Bare.output (colored s a)).1 v := by
  cases e : s.seen v with
  | none => cases h : a.1 v <;> simp [mark,Bare.output,colored,e,h]
  | some j => simp [mark,Bare.output,colored,e,(valid v j e).ne]

theorem mark_rows {s : Bare.Colors V} (valid : stamped s) (a : Side V) (xs : List V) :
    List.zipWith (mark s.count) (xs.map (Bare.output s).1) (xs.map a.1) =
      xs.map (Bare.output (colored s a)).1 := by
  rw [List.zipWith_map,List.zipWith_self]
  exact List.map_congr_left (fun v _ => mark_eq valid a v)

theorem stamped_le {s : Bare.Colors V} (valid : stamped s) (v : V) :
    (Bare.output s).1 v ≤ s.count := by
  cases e : s.seen v with
  | none => simp [Bare.output,e]
  | some i => simpa [Bare.output,e] using (valid v i e).le

def paint (p : Move J V) : ℕ → Bare.Colors V → Parser J V (Bare.Colors V)
  | 0, s => ret s
  | n+1, s =>
    if s.live.card = 0 then ret s
    else chain (p s.live s.book) (fun a => paint p n (colored s a))

def Plays (M : Model J V) (p : Move J V) (g : Rounds.Step V (Ledger V))
    (c : Finset V → Count V) :=
  ∀ Z, Z ⊆ M.verts → ∀ s, Below (g Z s).2 M.bound →
    Dialogue.Covers M.localRun M.legal (p Z s) (g Z s) (Tally.mass M.verts (c Z) s)

variable {M : Model J V} {p : Move J V} {g : Rounds.Step V (Ledger V)}
    {c : Finset V → Count V}

theorem paint_ok (growth : ∀ Z s, Below s (g Z s).2) (ok : Plays M p g c)
    (n : ℕ) (s : Bare.Colors V) (sub : s.live ⊆ M.verts)
    (cap : Below (Rounds.run g n s.live s.book).2 M.bound) :
    Dialogue.Covers M.localRun M.legal (paint p n s) ((Bare.paint g)^[n] s)
      (Tally.mass M.verts (Tally.rounds g c n s.live) s.book) := by
  induction n generalizing s with
  | zero => exact returned _ _
  | succ n ih =>
    rw [paint]
    by_cases zero : s.live.card = 0
    · have eq : Bare.paint g s = s := by simp [Bare.paint,zero]
      rw [ite_eq_left zero,Function.iterate_fixed eq]
      exact returned _ _
    let a := g s.live s.book
    let t := colored s a
    have le : Below (Rounds.run g n t.live t.book).2 M.bound := by
      rw [Rounds.run,ite_eq_right zero] at cap
      exact cap
    have step := ok s.live sub s.book ((Tally.grows_loop g growth n t.live t.book).trans le)
    have next := ih t ((filter_subset _ s.live).trans sub) le
    have eq : Bare.paint g s = t := by rw [Bare.paint,ite_eq_right zero]; rfl
    rw [ite_eq_right zero,Function.iterate_succ_apply,eq,Tally.mass_loop _ _ _ _ zero]
    exact step.then_do (k := fun a => paint p n (colored s a)) next
end

/-! Convert the first-hit buffer to the exact labels of the reference loop. The remaining set may be empty initially. -/

section
variable {V J : Type}

def run (p : Move J V) (U : Finset V) (s : Ledger V) :=
  Dialogue.convert Bare.output (paint p U.card (Bare.fresh U s))

theorem run_ok {M : Model J V} {p : Move J V} {g : Rounds.Step V (Ledger V)}
    {c : Finset V → Count V} (growth : ∀ Z s, Below s (g Z s).2) (ok : Plays M p g c)
    {U : Finset V} (sub : U ⊆ M.verts) :
    Meets M (run p U) (Rounds.run g U.card U) (Tally.rounds g c U.card U) := by
  intro s cap
  have h := (paint_ok growth ok U.card (Bare.fresh U s) sub cap).map Bare.output
  rw [Bare.colors_eq] at h
  exact h
end

end Polylog.Fund.Replay
