import Polylog.RetryRun

/-! Keep the last state as a witness to the reference output. The code need not distinguish states with different proof data. Size depends only on the source of each step. -/

namespace Polylog.Exact.HaltBits
open Compile Work Fund Shared.LP Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open EventBits (journal)
open ScaleInput (node)
open SeedBits (input)
open VisitBits (desc)
open RetryBits (code result)
attribute [local irreducible] Lookup.pick Reader.walk Model.run jointAnswer Samples.offset

section
variable {S O : Type} (step : S → O ⊕ S) (ok : S → Prop) (encode : S → Word)
    (f : Word → Word)
    (keep : ∀ s t, ok s → step s = .inr t → ok t)
    (live : ∀ s, ok s → f (true :: encode s) =
      Sum.elim (fun _ => false :: encode s) (fun t => true :: encode t) (step s))
    (stop : ∀ w, f (false :: w) = false :: w)

include keep live stop

theorem witness (n : ℕ) {s : S} {out : O} (good : ok s)
    (done : Work.drive step n s = some out) :
    ∃ z, ok z ∧ step z = .inl out ∧ ∀ m ≥ n, f^[m] (true :: encode s) = false :: encode z := by
  induction n generalizing s with
  | zero => simp [Work.drive] at done
  | succ n ih =>
    cases h : step s with
    | inl o =>
      simp only [Work.drive,h,Option.some.injEq] at done
      subst o
      refine ⟨s,good,h,?_⟩
      rintro (_ | m) enough
      · omega
      rw [Function.iterate_succ_apply,live s good,h]
      exact Function.iterate_fixed (stop _) m
    | inr t =>
      simp only [Work.drive,h] at done
      obtain ⟨z,hz,final,eq⟩ := ih (keep s t good h) done
      refine ⟨z,hz,final,?_⟩
      rintro (_ | m) enough
      · omega
      rw [Function.iterate_succ_apply,live s good,h]
      exact eq m (Nat.le_of_succ_le_succ enough)

theorem sizes {bound : ℕ} (size : ∀ s, ok s → (encode s).length + 1 ≤ bound)
    (i : ℕ) {s : S} (good : ok s) :
    (f^[i] (true :: encode s)).length ≤ bound := by
  induction i generalizing s with
  | zero => exact size s good
  | succ i ih =>
    rw [Function.iterate_succ_apply,live s good]
    cases h : step s with
    | inl o =>
      change (f^[i] (false :: encode s)).length ≤ bound
      rw [Function.iterate_fixed (stop _) i]
      exact size s good
    | inr t => exact ih (keep s t good h)
end

/-! The single graph counter bounds both the number of passes and the space for the journal. Keep the unmodified graph and price in a separate part of the bound. -/

section
noncomputable def execute (f c : Word → Word) (w : Word) :=
  let clock := c (items w)
  let start := true :: w
  (BoundedIteration.run f (pack clock (start ++ clock) start)).tail

noncomputable def execute_machine {f c : Word → Word} (body : PolyComputes f)
    (counter : PolyComputes c) : PolyComputes (execute f c) :=
  let clock := after items_computes counter
  let start := Compile.prepend true id_computes
  let raw := pack_computes clock (start.append clock) start
  let m := after (after raw (BoundedIteration.run_computes body)) WordOperations.tail_computes
  m

theorem execute_eq (f c : Word → Word) (w : Word)
    (bound : ∀ i, (f^[i] (true :: w)).length ≤ (true :: w).length + (c (items w)).length) :
    execute f c w = (f^[(c (items w)).length] (true :: w)).tail := by
  unfold execute
  dsimp only
  exact congrArg List.tail (BoundedIteration.run_eq f (c (items w)) ((true :: w) ++ c (items w))
    (true :: w) (fun i _ => by rw [List.length_append]; exact bound i))

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ}

theorem source_size (s : Compute.State V) (n : ℕ) (hl : (journal node s.2.2).length ≤ n) :
    (code G k s).length + 1 ≤ (true :: input G k []).length + n := by
  simp only [RetryBits.code,input,length_pack,List.length_cons]
  omega

theorem keep (pos : 0 < G.verts.card) (hb : 0 < b) (s t : Compute.State V)
    (inv : (referenceStore G b k).inv s)
    (eq : (referenceStore G b k).step G b k s = .inr t) :
    (referenceStore G b k).inv t := by
  have h := (reference_local G b k pos hb).pass pos inv
  rw [eq] at h
  exact h.1
end

/-! Uniform stopping theorem for a nonempty graph. The returned journal is from an actual terminal step with the exact reference package. -/

section
theorem uniform_trial (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ}, G.verts = Finset.univ → 0 < G.verts.card → k ≤ Units.hi G →
      let C := referenceStore G b k
      ∃ s : Compute.State V, C.inv s ∧ C.step G b k s = .inl (C.package G b k) ∧
        run (input G k []) = code G k s := by
  obtain ⟨f,⟨mf⟩,stop,advance⟩ := RetryBits.uniform_advance b hb
  obtain ⟨p,hp⟩ := RoomBits.polynomial b hb
  let c := PolynomialCounter.choose p
  refine ⟨execute f c.word,⟨execute_machine mf c.computes⟩,?_⟩
  intro V ord ft G rel k full pos budget
  let C := referenceStore G b k
  let n := (chooseScale G.verts.card b).fuel
  let w := input G k []
  let m := (c.word (items w)).length
  have length : m = p.eval (graph node G).length := by
    rw [show m = _ from c.word_length (items w)]
    rw [show items w = graph node G from items_pack _ _ _]
  have localOk := reference_local G b k pos hb
  have start : C.inv C.start := localOk.init
  have good (s : Compute.State V) (inv : C.inv s) : Compute.Good G b k s.2.2 :=
    ⟨pos,hb,s.1,s.2.1,inv⟩
  have room (s : Compute.State V) (inv : C.inv s) :
      (code G k s).length + 1 ≤ (true :: w).length + m :=
    source_size s m ((hp full (good s inv)).2.2.2.trans_eq length.symm)
  have enough : n ≤ m := (hp full (good C.start start)).2.2.1.trans_eq length.symm
  have live (s : Compute.State V) (inv : C.inv s) :
      f (true :: code G k s) = Sum.elim (fun _ => false :: code G k s)
        (fun t => true :: code G k t) (C.step G b k s) := by
    have e : f (true :: code G k s) = result G k s (C.step G b k s) :=
      advance full pos budget inv
    rw [e]
    cases C.step G b k s <;> rfl
  have done : Work.drive (C.step G b k) n C.start = some (C.package G b k) := by
    obtain ⟨o,h,_⟩ := (localOk.checked pos hb).checked.done
    change Work.drive (C.step G b k) n C.start =
      some (((C.driver G b k).engine (chooseScale G.verts.card b)).run.getD _)
    rw [h]
    exact h
  obtain ⟨s,inv,eq,out⟩ := witness (C.step G b k) C.inv (code G k) f (keep pos hb)
    live stop n start done
  refine ⟨s,inv,eq,?_⟩
  have bound := fun i => sizes (C.step G b k) C.inv (code G k) f (keep pos hb)
    live stop room i start
  rw [execute_eq f c.word w bound]
  exact congrArg List.tail (out m enough)
end

end Polylog.Exact.HaltBits
