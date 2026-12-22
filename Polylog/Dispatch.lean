import Polylog.Source

/-! Local conditions on a prepared record. They refer only to old
answers, fields of the stored queries, the choice of a radius and
contracts on smaller domains. No final score or crossing is supplied. -/
namespace Polylog.Fund
open Finset Windows Shared Anchor Anchor.Scene
variable {V : Type} [DecidableEq V]

def OldSmall (D : Record V) (f : Slot → V → ℕ) :=
  ∀ i ∈ D.old, ∀ u ∈ D.X i, ∀ v ∈ D.X i, f i u = f i v → D.d u v < D.target i

abbrev Spec (V : Type) := Task V → (V → ℕ) → Finset V → Matrix V → ℚ → Prop

inductive Dispatch (P : Plan V) (jobs : Spec V) (D : Record V) (f : Slot → V → ℕ) (Z : Finset V) :
    (State V → (V → Bool) × State V) → Prop
  | finish (small : ∀ u ∈ Z, ∀ v ∈ Z, D.d u v < D.τ) : Dispatch P jobs D f Z (fun s => (fun _ => true,s))
  | playAt {I : Type} [DecidableEq I] {F : Scene V} {J : Family (V := V) I}
      {A : Padded.Bank V I} {y : I → V → ℚ} {E : Finset V} {i : Slot}
      {order : List V} {l : List I} {new : I × ℕ → Finset V → Task V}
      (ord : ∀ u ∈ D.U, u ∈ order) (test : i ∈ D.tests)
      (dist : F.d = D.d) (shared : J.t = D.t i)
      (old : ∀ u ∈ Z, J.exc u = true →
        i ∈ D.old ∧ u ∈ D.X i ∧ J.old u = rep order (D.X i) (f i) u)
      (level : i ≤ D.m) (rad : F.radius*Plan.C^i = D.τ)
      (p : J.Prepared F Z (A.windows y) P.G P.B) (snap : Family.Snapshot F J A Z E)
      (slots : A.P = 400*P.L*P.R) (hh : A.H ≤ 2*P.L)
      (all : ∀ i, i ∈ l) (tests : l.length ≤ P.G.verts.card^2)
      (child : ∀ i : I × ℕ, i.2 < A.count → A.H*(A.domain E i).card ≤ A.s →
        ∀ X ⊆ A.domain E i, jobs (new i X) (reserve X P.R) X (J.e i.1) (A.width/4)) :
      Dispatch P jobs D f Z (play P order (J.pivot F) (A.windows y) Z l new)

structure Guided (P : Plan V) (D : Record V) : Prop where
  size : 2*P.G.verts.card ≤ 2^P.L
  depth : P.J ≤ P.L
  scale : P.Scaled D.m D.τ
  ready : D.Ready P
  dispatch : ∀ f, OldSmall D f → ∀ Z, Z ⊆ D.U → Z.Nonempty → Dispatch P (Contract P) D f Z (D.step f Z)

variable {D : Record V} {P : Plan V}

theorem Guided.plays (g : Guided P D) : D.Plays P := by
  intro f Z sub ne s a b av h
  have sm : OldSmall D f := fun i hi u hu v hv => (av.old i hi u hu v hv).1
  have choose := g.dispatch f sm Z sub ne
  generalize D.step f Z = step at choose ⊢
  cases choose with
  | finish small => exact close ne h small
  | @playAt I inst F J A y E i order l new ord test dist shared old j rad p snap slots hh all tests child =>
    have verts := sub.trans g.ready.bundle.verts
    have hn := card_pos.mpr (ne.mono verts)
    have hL : 1 ≤ P.L := by
      by_contra! h
      have size := g.size
      rw [show P.L = 0 by omega,pow_zero] at size
      omega
    have src := av.source (Q := J.pivot F) g.ready sub test dist shared ord old hL
      g.scale j rad p.geometry.pos.le (mesh slots)
    have le : F.radius ≤ D.τ := by
      rw [← rad]
      exact le_mul_of_one_le_right p.geometry.pos.le (one_le_pow₀ (by norm_num [Plan.C]))
    rw [← dist]
    exact play_spec h (fun u hu => ord u (sub hu)) verts p snap src le g.size
      ((Nat.pow_le_pow_right (by decide : 0 < 2) g.depth).trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)) slots hh all tests child

theorem Guided.contract (g : Guided P D) :
    Contract P D.run (reserve D.U (2^D.m)) D.U D.d D.τ := Record.verify g.ready g.plays

end Polylog.Fund


