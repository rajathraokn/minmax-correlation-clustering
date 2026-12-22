import Polylog.Deal

namespace Polylog.Fund
open Finset Windows Shared Anchor Anchor.Scene
variable {V I : Type} [DecidableEq V] [DecidableEq I]

def play (P : Plan V) (order : List V) (Q : Pivot V) (W : Windows V I)
    (Z : Finset V) (queries : List I) (new : I × ℕ → Finset V → Task V) (s : State V) :=
  let w := Q.scheduled W Z queries s.book P.L P.R
  deal order Q W Z w (fun i => new i (Q.child W w Z i)) s

variable {P : Plan V} {s : State V} {a b : V → ℕ} {Z E : Finset V} {order : List V}
    {F : Scene V} {J : Family (V := V) I} {A : Padded.Bank V I}
    {y : I → V → ℚ} {τ : ℚ} {l : List I} {new : I × ℕ → Finset V → Task V}

theorem play_spec (h : Good P s (a + reserve Z 1) b)
    (ord : ∀ u ∈ Z, u ∈ order) (sub : Z ⊆ P.G.verts)
    (p : J.Prepared F Z (A.windows y) P.G P.B) (snap : Family.Snapshot F J A Z E)
    (source : Source P s Z (J.pivot F) A.width) (le : F.radius ≤ τ)
    (size : 2*P.G.verts.card ≤ 2^P.L) (hr : P.R ≤ 4^P.L)
    (slots : A.P = 400*P.L*P.R) (hh : A.H ≤ 2*P.L)
    (all : ∀ i, i ∈ l) (tests : l.length ≤ P.G.verts.card^2)
    (child : ∀ i : I × ℕ, i.2 < A.count → A.H*(A.domain E i).card ≤ A.s →
      ∀ X ⊆ A.domain E i, Contract P (new i X) (reserve X P.R) X (J.e i.1) (A.width/4)) :
    Round P a b Z F.d τ s (play P order (J.pivot F) (A.windows y) Z l new s) := by
  let Q := J.pivot F
  let W := A.windows y
  let w := Q.scheduled W Z l s.book P.L P.R
  obtain ⟨cover,valid,ok⟩ := Pivot.schedule_ok p.geometry p.signals sub l all s.book
    h.bank size P.pos hr (A.room P.pos slots hh) tests (h.pivot (sub p.center))
  refine deal_spec (W := W) (w := w) (order := order) (e := J.e)
    (job := fun i => new i (Q.child W w Z i)) h ord source p.center ok
    (Pivot.is_child p.signals valid) ?_ ?_
  · intro i hi
    exact child i (valid i hi) (A.capacity (valid i hi) E snap.quota) _
      (Family.child_subset p snap hi)
  · intro f reps
    apply Pivot.resolve p.geometry p.signals le cover valid
    apply p.child_small
    intro i hi u hu
    obtain ⟨mem,small⟩ := reps i hi u hu
    exact ⟨p.sub (mem_filter.mp mem).1,small.le⟩

end Polylog.Fund
