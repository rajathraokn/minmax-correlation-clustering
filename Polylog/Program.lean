import Polylog.Dispatch

/-! A finite extraction program is generated entirely by local rules.
The child relation indexes stored subprograms. A proof of membership
does not supply a bound on loads, payments or visits. -/
namespace Polylog.Fund
open Finset Shared
variable {V : Type} [DecidableEq V] {P : Plan V} {jobs : Spec V}

structure Node (P : Plan V) (D : Record V) (jobs : Spec V) : Prop where
  size : 2*P.G.verts.card ≤ 2^P.L
  depth : P.J ≤ P.L
  scale : P.Scaled D.m D.τ
  bundle : Bundle P D.U D.d D.tests D.t
  nodup : D.old.Nodup
  index : ∀ i ∈ D.old, i < D.m
  sub : ∀ i ∈ D.old, D.X i ⊆ D.U
  old : ∀ i ∈ D.old, jobs (D.jobs i) (oldCost D.m D.X i) (D.X i) D.d (D.target i)
  choose : ∀ f, OldSmall D f → ∀ Z, Z ⊆ D.U → Z.Nonempty →
    Dispatch P jobs D f Z (D.step f Z)

inductive Program (P : Plan V) : Spec V
  | leaf {U : Finset V} {k : V → ℕ} {d : Matrix V} {τ : ℚ}
      (small : ∀ u ∈ U, ∀ v ∈ U, d u v < τ) : Program P done k U d τ
  | node {D : Record V} {children : Spec V}
      (localData : Node P D children)
      (child : ∀ a b c d t, children a b c d t → Program P a b c d t) :
      Program P D.run (reserve D.U (2^D.m)) D.U D.d D.τ

theorem Node.guide {D : Record V} (h : Node P D jobs)
    (ih : ∀ a b c d t, jobs a b c d t → Contract P a b c d t) :
    Guided P D := by
  refine ⟨h.size,h.depth,h.scale,⟨h.bundle,h.nodup,h.index,h.sub,
    fun i hi => ih _ _ _ _ _ (h.old i hi)⟩,?_⟩
  intro f sm Z sub ne
  have act := h.choose f sm Z sub ne
  generalize D.step f Z = step at act ⊢
  cases act with
  | finish small => exact .finish small
  | @playAt I inst F J A y E i order l new ord test dist shared old j rad p snap slots hh all tests child =>
    exact .playAt (i := i) ord test dist shared old j rad p snap slots hh all tests
      (fun r hr s X sub => ih _ _ _ _ _ (child r hr s X sub))

theorem Program.sound {a b c d t} (run : Program P a b c d t) : Contract P a b c d t := by
  induction run with
  | leaf small => exact finish small
  | node h _ ih => exact (h.guide ih).contract

end Polylog.Fund

