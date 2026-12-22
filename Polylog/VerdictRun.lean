import Polylog.HaltRun

/-! A terminal reference package has exactly the last root answer, whether or not a page was produced. -/

namespace Polylog.Exact.VerdictBits
open Compile Work Fund Shared.LP Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open EventBits (journal)
open ScaleInput (node)
open SeedBits (input)
open RetryBits (code)
attribute [local irreducible] Lookup.pick Reader.walk Model.run jointAnswer Samples.offset

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {s : Compute.State V} {D : Package V}

theorem root_eq (done : (referenceStore G b k).step G b k s = .inl D) :
    D.rootRun G k = Compute.query G b k s.2.2 := by
  let C := referenceStore G b k
  change C.step G b k s = _ at done
  rw [Store.step] at done
  cases t : C.query G k s with
  | none =>
    rw [t] at done
    rw [← Sum.inl.inj done]
    rfl
  | some x =>
    rw [t] at done
    dsimp only at done
    cases u : C.trace G b k s x with
    | error e => rw [u] at done; contradiction
    | ok page =>
      rw [u] at done
      rw [← Sum.inl.inj done]
      rfl

noncomputable def test (G : Graph V) [DecidableRel G.hard] (b : ℕ) :=
  Package.test G b (fun j => (referenceStore G b j).package G b j)

theorem present (done : (referenceStore G b k).step G b k s =
    .inl ((referenceStore G b k).package G b k)) :
    (test G b k).isSome = (Compute.query G b k s.2.2).isSome := by
  rw [test,Package.test,root_eq done]
  exact Option.isSome_map
end

/-! Uniform one-bit decision for every admissible binary trial. Computing a decision does not require computing any colors. -/

section
theorem uniform_test (b : ℕ) (hb : 0 < b) :
    ∃ accept : Word → Bool, Nonempty (PolyComputes (fun w => [accept w])) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ}, G.verts = Finset.univ → 0 < G.verts.card → k ≤ Units.hi G →
      accept (input G k []) = (test G b k).isSome := by
  obtain ⟨run,⟨m⟩,trial⟩ := HaltBits.uniform_trial b hb
  obtain ⟨seed,⟨a⟩,ok⟩ := SeedBits.uniform_seed b hb
  refine ⟨fun w => (seed (run w)).head?.getD false,
    ⟨after (after m a) head_computes⟩,?_⟩
  intro V ord ft G rel k full pos budget
  obtain ⟨s,_,done,eq⟩ := trial full pos budget
  dsimp only
  rw [eq,RetryBits.code,ok G k s.2.2 full,present done]
  rfl
end

end Polylog.Exact.VerdictBits
