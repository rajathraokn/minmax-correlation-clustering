/-
Modified file. This module contains code from OpenAI's Lean library
https://github.com/openai/math (commit 231fff3d84657fd4e36282e32c099d048bbe6b68,
directory lean/OAI/Combinatorics/KMedianRecovery/), licensed under the Apache
License 2.0; see machine/LICENSE-OpenAI-Math. The upstream code was changed for
this release: whole files or excerpts were concatenated into this module, in some
modules together with project code, and ported from Lean 4.34.1 / Mathlib d13f23b
to Lean 4.20.1 / Mathlib 5c0c94b by mechanical rewriting. machine/README.md
describes the changes, and machine/PROVENANCE.json lists the upstream files.
-/
import Mathlib

@[elab_as_elim] def List.twoStepInduction {α : Type u} {motive : List α → Sort v}
    (nil : motive []) (singleton : ∀ a, motive [a])
    (cons_cons : ∀ a b xs, motive xs → motive (b :: xs) → motive (a :: b :: xs)) :
    ∀ xs, motive xs
  | [] => nil
  | [a] => singleton a
  | a :: b :: xs => cons_cons a b xs (List.twoStepInduction nil singleton cons_cons xs)
      (List.twoStepInduction nil singleton cons_cons (b :: xs))

namespace Turing

structure TapePoly {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) extends TM2ComputableAux αΓ βΓ where
  time : Polynomial ℕ
  outputsFun : ∀ a,
    TM2OutputsInTime tm (List.map inputAlphabet.invFun (ea a))
      (some (List.map outputAlphabet.invFun (eb (f a)))) (time.eval (ea a).length)

end Turing

namespace OAI.MetricKMedianRecovery

def pairBits (p : List Bool × List Bool) : List Bool :=
  p.1.flatMap (fun b => [true, b]) ++ [false] ++ p.2

end OAI.MetricKMedianRecovery

namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2

structure Program where
  K : Type
  [kDecidableEq : DecidableEq K]
  [kFinite : Fintype K]
  input : K
  output : K
  Label : Type
  [labelFinite : Fintype Label]
  main : Label
  State : Type
  [stateFinite : Fintype State]
  initial : State
  code : Label → TM2.Stmt (fun _ : K => Bool) Label State

attribute [instance] Program.kDecidableEq Program.kFinite Program.labelFinite Program.stateFinite

abbrev Program.machine (p : Program) : FinTM2 where
  K := p.K
  k₀ := p.input
  k₁ := p.output
  Γ _ := Bool
  Λ := p.Label
  main := p.main
  σ := p.State
  initialState := p.initial
  m := p.code

abbrev Stacks (K : Type) := K → List Bool

noncomputable def embedStacks {K L : Type} (e : K ↪ L) (s : Stacks K) : Stacks L := by
  classical
  exact fun l => if h : ∃ k, e k = l then s h.choose else []

lemma embedStacks_apply {K L : Type} (e : K ↪ L) (s : Stacks K) (k : K) :
    embedStacks e s (e k) = s k := by
  classical
  simp only [embedStacks,dif_pos (show ∃ j, e j = e k from ⟨k,rfl⟩)]
  congr 1
  exact e.injective (Classical.choose_spec (show ∃ j, e j = e k from ⟨k,rfl⟩))

lemma embedStacks_not_image {K L : Type} (e : K ↪ L) (s : Stacks K) (l : L)
    (h : ¬∃ k, e k = l) : embedStacks e s l = [] := by
  classical
  simp only [embedStacks,dif_neg h]

lemma embedStacks_update {K L : Type} [DecidableEq K] [DecidableEq L]
    (e : K ↪ L) (s : Stacks K) (k : K) (v : List Bool) :
    embedStacks e (Function.update s k v) = Function.update (embedStacks e s) (e k) v := by
  classical
  funext l
  by_cases h : ∃ j, e j = l
  · obtain ⟨j,rfl⟩ := h
    simp only [embedStacks_apply,Function.update_apply,e.injective.eq_iff]
  · rw [embedStacks_not_image e _ l h,Function.update_of_ne (by intro he; exact h ⟨k,he.symm⟩),
      embedStacks_not_image e s l h]

section Rename
variable {K L A B S T : Type} [DecidableEq K] [DecidableEq L]

def renameStmt (ek : K ↪ L) (el : A → B) (es : S → T) (rs : T → S)
    (ret : Option B) : TM2.Stmt (fun _ : K => Bool) A S → TM2.Stmt (fun _ : L => Bool) B T
  | .push k f q => .push (ek k) (fun t => f (rs t)) (renameStmt ek el es rs ret q)
  | .peek k f q => .peek (ek k) (fun t b => es (f (rs t) b)) (renameStmt ek el es rs ret q)
  | .pop k f q => .pop (ek k) (fun t b => es (f (rs t) b)) (renameStmt ek el es rs ret q)
  | .load f q => .load (fun t => es (f (rs t))) (renameStmt ek el es rs ret q)
  | .branch f q r => .branch (fun t => f (rs t))
      (renameStmt ek el es rs ret q) (renameStmt ek el es rs ret r)
  | .goto f => .goto (fun t => el (f (rs t)))
  | .halt => match ret with | none => .halt | some b => .goto (fun _ => b)

noncomputable def renameCfg (ek : K ↪ L) (el : A → B) (es : S → T)
    (ret : Option B) (c : TM2.Cfg (fun _ : K => Bool) A S) : TM2.Cfg (fun _ : L => Bool) B T :=
  ⟨c.l.elim ret (fun a => some (el a)), es c.var, embedStacks ek c.stk⟩

lemma stepAux_rename (ek : K ↪ L) (el : A → B) (es : S → T) (rs : T → S)
    (h : ∀ s, rs (es s) = s) (ret : Option B)
    (q : TM2.Stmt (fun _ : K => Bool) A S) (s : S) (stk : Stacks K) :
    TM2.stepAux (renameStmt ek el es rs ret q) (es s) (embedStacks ek stk) =
      renameCfg ek el es ret (TM2.stepAux q s stk) := by
  induction q generalizing s stk with
  | push k f q ih =>
    simp only [renameStmt,TM2.stepAux,h,embedStacks_apply,←embedStacks_update]
    exact ih _ _
  | peek k f q ih =>
    simp only [renameStmt,TM2.stepAux,h,embedStacks_apply]
    exact ih _ _
  | pop k f q ih =>
    simp only [renameStmt,TM2.stepAux,h,embedStacks_apply,←embedStacks_update]
    exact ih _ _
  | load f q ih =>
    simp only [renameStmt,TM2.stepAux,h]
    exact ih _ _
  | branch f q r ihq ihr =>
    simp only [renameStmt,TM2.stepAux,h]
    cases f s <;> simp only [Bool.cond_false,Bool.cond_true]
    · exact ihr _ _
    · exact ihq _ _
  | goto f => simp only [renameStmt,TM2.stepAux,h,renameCfg,Option.elim_some]
  | halt => cases ret <;> rfl

end Rename

lemma iterate_transfer {S T : Type} (f : S → Option S) (g : T → Option T) (e : S → T)
    (h : ∀ s s', f s = some s' → g (e s) = some (e s')) (n : ℕ) (s s' : S)
    (he : (fun x : Option S => x.bind f)^[n] (some s) = some s') :
    (fun x : Option T => x.bind g)^[n] (some (e s)) = some (e s') := by
  induction n generalizing s with
  | zero => simpa only [Function.iterate_zero_apply,Option.some.injEq] using congrArg e (Option.some.inj he)
  | succ n ih =>
    rw [Function.iterate_succ_apply] at he ⊢
    change (fun x : Option S => x.bind f)^[n] (f s) = some s' at he
    change (fun x : Option T => x.bind g)^[n] (g (e s)) = some (e s')
    cases hf : f s with
    | none =>
      rw [hf] at he
      have hn : (fun x : Option S => x.bind f)^[n] none = none :=
        Function.iterate_fixed rfl n
      rw [hn] at he
      contradiction
    | some t =>
      rw [h s t hf]
      exact ih t (by simpa only [hf] using he)

end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2

lemma embedStacks_empty {K L : Type} (e : K ↪ L) :
    embedStacks e (fun _ => []) = fun _ => [] := by
  classical
  funext l
  simp only [embedStacks]
  split <;> rfl

lemma embedStacks_pure {K L : Type} [DecidableEq K] [DecidableEq L]
    (e : K ↪ L) (k : K) (bits : List Bool) :
    embedStacks e (Function.update (fun _ => []) k bits) =
      Function.update (fun _ => []) (e k) bits := by
  rw [embedStacks_update,embedStacks_empty]

lemma initList_bool (p : Program) (bits : List Bool) :
    initList p.machine bits = ⟨some p.main,p.initial,Function.update (fun _ => []) p.input bits⟩ := by
  unfold initList
  congr 1
  funext k
  simp only [Program.machine,Function.update_apply]
  split <;> rfl

lemma haltList_bool (p : Program) (bits : List Bool) :
    haltList p.machine bits = ⟨none,p.initial,Function.update (fun _ => []) p.output bits⟩ := by
  unfold haltList
  congr 1
  funext k
  simp only [Program.machine,Function.update_apply]
  split <;> rfl

namespace Composition
variable (p q : Program)

abbrev Stack := p.K ⊕ {k : q.K // k ≠ q.input}

def leftStack : p.K ↪ Stack p q := ⟨Sum.inl,Sum.inl_injective⟩

def rightStack : q.K ↪ Stack p q where
  toFun k := if h : k = q.input then Sum.inl p.output else Sum.inr ⟨k,h⟩
  inj' := by
    intro k j h
    by_cases hk : k = q.input <;> by_cases hj : j = q.input
    · exact hk.trans hj.symm
    · simp only [dif_pos hk,dif_neg hj] at h
      contradiction
    · simp only [dif_neg hk,dif_pos hj] at h
      contradiction
    · simp only [dif_neg hk,dif_neg hj,Sum.inr.injEq,Subtype.mk.injEq] at h
      exact h

@[simp] lemma rightStack_input : rightStack p q q.input = Sum.inl p.output := by
  simp [rightStack]

noncomputable abbrev program : Program where
  K := Stack p q
  input := Sum.inl p.input
  output := rightStack p q q.output
  Label := p.Label ⊕ q.Label
  main := Sum.inl p.main
  State := p.State × q.State
  initial := (p.initial,q.initial)
  code := fun l => match l with
    | .inl l => renameStmt (leftStack p q) Sum.inl (fun s => (s,q.initial)) Prod.fst
        (some (Sum.inr q.main)) (p.code l)
    | .inr l => renameStmt (rightStack p q) Sum.inr (fun s => (p.initial,s)) Prod.snd
        none (q.code l)

noncomputable def leftCfg : p.machine.Cfg → (program p q).machine.Cfg :=
  renameCfg (leftStack p q) Sum.inl (fun s => (s,q.initial)) (some (Sum.inr q.main))

noncomputable def rightCfg : q.machine.Cfg → (program p q).machine.Cfg :=
  renameCfg (rightStack p q) Sum.inr (fun s => (p.initial,s)) none

lemma left_step (s t : p.machine.Cfg) (h : p.machine.step s = some t) :
    (program p q).machine.step (leftCfg p q s) = some (leftCfg p q t) := by
  rcases s with ⟨l,v,stk⟩
  cases l with
  | none => simp only [FinTM2.step,TM2.step] at h; contradiction
  | some l =>
    simp only [FinTM2.step,TM2.step] at h
    have ht := Option.some.inj h
    subst t
    change some (TM2.stepAux (renameStmt (leftStack p q) Sum.inl
      (fun s => (s,q.initial)) Prod.fst (some (Sum.inr q.main)) (p.code l))
        (v,q.initial) (embedStacks (leftStack p q) stk)) = _
    rw [stepAux_rename _ _ _ _ (fun _ => rfl)]
    rfl

lemma right_step (s t : q.machine.Cfg) (h : q.machine.step s = some t) :
    (program p q).machine.step (rightCfg p q s) = some (rightCfg p q t) := by
  rcases s with ⟨l,v,stk⟩
  cases l with
  | none => simp only [FinTM2.step,TM2.step] at h; contradiction
  | some l =>
    simp only [FinTM2.step,TM2.step] at h
    have ht := Option.some.inj h
    subst t
    change some (TM2.stepAux (renameStmt (rightStack p q) Sum.inr
      (fun s => (p.initial,s)) Prod.snd none (q.code l))
        (p.initial,v) (embedStacks (rightStack p q) stk)) = _
    rw [stepAux_rename _ _ _ _ (fun _ => rfl)]
    rfl

lemma left_initial (bits : List Bool) :
    leftCfg p q (initList p.machine bits) = initList (program p q).machine bits := by
  rw [initList_bool,initList_bool]
  change (⟨some (Sum.inl p.main),(p.initial,q.initial),
      embedStacks (leftStack p q) (Function.update (fun _ => []) p.input bits)⟩ : (program p q).machine.Cfg) = _
  rw [embedStacks_pure]
  rfl

lemma handoff (bits : List Bool) :
    leftCfg p q (haltList p.machine bits) = rightCfg p q (initList q.machine bits) := by
  rw [haltList_bool,initList_bool]
  change (⟨some (Sum.inr q.main),(p.initial,q.initial),
    embedStacks (leftStack p q) (Function.update (fun _ => []) p.output bits)⟩ : (program p q).machine.Cfg) =
    ⟨some (Sum.inr q.main),(p.initial,q.initial),
    embedStacks (rightStack p q) (Function.update (fun _ => []) q.input bits)⟩
  rw [embedStacks_pure,embedStacks_pure,rightStack_input]
  rfl

lemma right_final (bits : List Bool) :
    rightCfg p q (haltList q.machine bits) = haltList (program p q).machine bits := by
  rw [haltList_bool,haltList_bool]
  change (⟨none,(p.initial,q.initial),
      embedStacks (rightStack p q) (Function.update (fun _ => []) q.output bits)⟩ : (program p q).machine.Cfg) = _
  rw [embedStacks_pure]

noncomputable def outputs {x y z : List Bool} {m n : ℕ}
    (hp : TM2OutputsInTime p.machine x (some y) m)
    (hq : TM2OutputsInTime q.machine y (some z) n) :
    TM2OutputsInTime (program p q).machine x (some z) (n+m) := by
  have h1 := iterate_transfer p.machine.step (program p q).machine.step (leftCfg p q)
    (left_step p q) hp.steps (initList p.machine x) (haltList p.machine y) hp.evals_in_steps
  have h2 := iterate_transfer q.machine.step (program p q).machine.step (rightCfg p q)
    (right_step p q) hq.steps (initList q.machine y) (haltList q.machine z) hq.evals_in_steps
  rw [left_initial,handoff] at h1
  rw [right_final] at h2
  refine ⟨⟨hq.steps+hp.steps,?_⟩,Nat.add_le_add hq.steps_le_m hp.steps_le_m⟩
  change (fun x : Option (program p q).machine.Cfg => x.bind (program p q).machine.step)^[hq.steps+hp.steps]
    (some (initList (program p q).machine x)) = some (haltList (program p q).machine z)
  rw [Function.iterate_add_apply,h1,h2]

end Composition
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2

section Length
variable {K A S : Type} [DecidableEq K] [Fintype K]

def stackLength (stk : Stacks K) : ℕ := ∑ k, (stk k).length

def pushBound : TM2.Stmt (fun _ : K => Bool) A S → ℕ
  | .push _ _ q => pushBound q + 1
  | .peek _ _ q => pushBound q
  | .pop _ _ q => pushBound q
  | .load _ q => pushBound q
  | .branch _ q r => max (pushBound q) (pushBound r)
  | .goto _ => 0
  | .halt => 0

lemma stackLength_pure (k : K) (bits : List Bool) :
    stackLength (Function.update (fun _ => []) k bits) = bits.length := by
  simp [stackLength,Function.update_apply,apply_ite]

lemma stackLength_update_le (stk : Stacks K) (k : K) (bits : List Bool) (d : ℕ)
    (h : bits.length ≤ (stk k).length+d) :
    stackLength (Function.update stk k bits) ≤ stackLength stk + d := by
  have he : (fun j => (Function.update stk k bits j).length) =
      Function.update (fun j => (stk j).length) k bits.length := by
    funext j
    simp only [Function.update_apply]
    split <;> rfl
  unfold stackLength
  rw [he,Finset.sum_update_of_mem (Finset.mem_univ k)]
  have hs := Finset.sum_eq_add_sum_diff_singleton (s := Finset.univ)
    (f := fun j => (stk j).length) (Finset.mem_univ k)
  omega

lemma stepAux_length (stmt : TM2.Stmt (fun _ : K => Bool) A S) (s : S) (stk : Stacks K) :
    stackLength (TM2.stepAux stmt s stk).stk ≤ stackLength stk + pushBound stmt := by
  induction stmt generalizing s stk with
  | push k f q ih =>
    apply (ih s (Function.update stk k (f s :: stk k))).trans
    have hl := stackLength_update_le stk k (f s :: stk k) 1 (by simp)
    change _ ≤ _ + (pushBound q+1)
    omega
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    apply (ih _ (Function.update stk k (stk k).tail)).trans
    have hl := stackLength_update_le stk k (stk k).tail 0 (by simp)
    change _ ≤ _ + pushBound q
    omega
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
    simp only [TM2.stepAux,pushBound]
    cases hf : f s <;> simp only [Bool.cond_false,Bool.cond_true]
    · exact (ihr _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ihq _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp only [TM2.stepAux,pushBound,Nat.add_zero,le_refl]
  | halt => simp only [TM2.stepAux,pushBound,Nat.add_zero,le_refl]

end Length

noncomputable def Program.maxPush (p : Program) : ℕ := Finset.univ.sup (fun l => pushBound (p.code l))

lemma Program.step_length (p : Program) (s t : p.machine.Cfg) (h : p.machine.step s = some t) :
    stackLength t.stk ≤ stackLength s.stk + p.maxPush := by
  rcases s with ⟨l,v,stk⟩
  cases l with
  | none => simp only [FinTM2.step,TM2.step] at h; contradiction
  | some l =>
    simp only [FinTM2.step,TM2.step] at h
    have ht := Option.some.inj h
    subst t
    have hb : pushBound (p.code l) ≤ p.maxPush :=
      Finset.le_sup (f := fun l => pushBound (p.code l)) (Finset.mem_univ l)
    exact (stepAux_length (p.code l) v stk).trans (Nat.add_le_add_left hb _)

lemma iterate_length {S : Type} (f : S → Option S) (len : S → ℕ) (c : ℕ)
    (h : ∀ s t, f s = some t → len t ≤ len s+c) (n : ℕ) (s t : S)
    (he : (fun x : Option S => x.bind f)^[n] (some s) = some t) :
    len t ≤ len s+n*c := by
  induction n generalizing s with
  | zero =>
    have ht : s = t := Option.some.inj he
    subst t
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply] at he
    change (fun x : Option S => x.bind f)^[n] (f s) = some t at he
    cases hf : f s with
    | none =>
      rw [hf,Function.iterate_fixed rfl n] at he
      contradiction
    | some u =>
      have hi := ih u (by simpa only [hf] using he)
      have hs := h s u hf
      simp only [Nat.succ_mul]
      omega

lemma Program.output_length (p : Program) {x y : List Bool} {m : ℕ}
    (h : TM2OutputsInTime p.machine x (some y) m) :
    y.length ≤ x.length+m*p.maxPush := by
  have hl := iterate_length p.machine.step (fun s => stackLength s.stk) p.maxPush
    p.step_length h.steps (initList p.machine x) (haltList p.machine y) h.evals_in_steps
  simp only [initList_bool,haltList_bool,stackLength_pure] at hl
  exact hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right p.maxPush h.steps_le_m) _)

structure PolyComputes (f : List Bool → List Bool) where
  program : Program
  time : Polynomial ℕ
  outputs : ∀ x, TM2OutputsInTime program.machine x (some (f x)) (time.eval x.length)

noncomputable def PolyComputes.toTM2 {f : List Bool → List Bool} (h : PolyComputes f) :
    Turing.TapePoly id id f where
  tm := h.program.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := h.time
  outputsFun x := by simpa using h.outputs x

lemma polynomial_monotone (P : Polynomial ℕ) : Monotone (fun n => P.eval n) := by
  intro n m h
  simp only [Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i))

noncomputable def PolyComputes.comp {f g : List Bool → List Bool}
    (hf : PolyComputes f) (hg : PolyComputes g) : PolyComputes (g ∘ f) where
  program := Composition.program hf.program hg.program
  time := hg.time.comp (Polynomial.X + hf.time * Polynomial.C hf.program.maxPush) + hf.time
  outputs x := by
    have hlen := hf.program.output_length (hf.outputs x)
    have hh := Composition.outputs hf.program hg.program (hf.outputs x) (hg.outputs (f x))
    refine ⟨hh.toEvalsTo,?_⟩
    apply hh.steps_le_m.trans
    simp only [Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X]
    exact Nat.add_le_add_right (polynomial_monotone hg.time hlen) _

end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2

lemma unit_update {α : Type} (f : Unit → α) (a : α) :
    Function.update f () a = fun _ => a := by
  funext u
  cases u
  simp only [Function.update_self]

noncomputable def step_then {S : Type} {f : S → Option S} {s t : S} {z : Option S} {n : ℕ}
    (h : f s = some t) (ht : EvalsToInTime f t z n) : EvalsToInTime f s z (n+1) := by
  refine ⟨⟨ht.steps+1,?_⟩,Nat.add_le_add_right ht.steps_le_m 1⟩
  rw [Function.iterate_succ_apply]
  change (fun x : Option S => x.bind f)^[ht.steps] (f s) = z
  rw [h]
  exact ht.evals_in_steps

noncomputable def time_mono {S : Type} {f : S → Option S} {s : S} {z : Option S} {m n : ℕ}
    (h : EvalsToInTime f s z m) (hm : m ≤ n) : EvalsToInTime f s z n :=
  ⟨h.toEvalsTo,h.steps_le_m.trans hm⟩

noncomputable def one_step {S : Type} {f : S → Option S} {s t : S}
    (h : f s = some t) : EvalsToInTime f s (some t) 1 :=
  ⟨⟨1,h⟩,le_rfl⟩

def discardPrefix : List Bool → List Bool
  | true :: _ :: bits => discardPrefix bits
  | true :: [] => []
  | false :: bits => bits
  | [] => []

lemma discardPrefix_pair (x y : List Bool) :
    discardPrefix (x.flatMap (fun b => [true,b]) ++ [false] ++ y) = y := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa only [List.flatMap_cons,List.cons_append,List.nil_append,discardPrefix] using ih

abbrev tailProgram : Program where
  K := Unit
  input := ()
  output := ()
  Label := Unit
  main := ()
  State := Option Bool
  initial := none
  code _ := .pop () (fun _ b => b)
    (.branch (fun s => decide (s = some true))
      (.pop () (fun _ _ => none) (.goto (fun _ => ())))
      (.load (fun _ => none) .halt))

def tailCfg (xs : List Bool) : tailProgram.machine.Cfg := ⟨some (),none,fun _ => xs⟩
def tailEnd (xs : List Bool) : tailProgram.machine.Cfg := ⟨none,none,fun _ => xs⟩

lemma tail_initial (xs : List Bool) : initList tailProgram.machine xs = tailCfg xs := by
  exact (initList_bool tailProgram xs).trans
    (congrArg (fun stk : Unit → List Bool => (⟨some (),none,stk⟩ : tailProgram.machine.Cfg))
      (unit_update (fun _ => []) xs))

lemma tail_final (xs : List Bool) : haltList tailProgram.machine xs = tailEnd xs := by
  exact (haltList_bool tailProgram xs).trans
    (congrArg (fun stk : Unit → List Bool => (⟨none,none,stk⟩ : tailProgram.machine.Cfg))
      (unit_update (fun _ => []) xs))

lemma tail_step_nil : tailProgram.machine.step (tailCfg []) = some (tailEnd []) := by
  simp [FinTM2.step,tailCfg,tailEnd,tailProgram,TM2.step,TM2.stepAux]


lemma tail_step_false (xs : List Bool) :
    tailProgram.machine.step (tailCfg (false::xs)) = some (tailEnd xs) := by
  simp [FinTM2.step,tailCfg,tailEnd,tailProgram,TM2.step,TM2.stepAux,unit_update]


lemma tail_step_true (xs : List Bool) :
    tailProgram.machine.step (tailCfg (true::xs)) = some (tailCfg xs.tail) := by
  simp [FinTM2.step,tailCfg,tailProgram,TM2.step,TM2.stepAux,unit_update]


noncomputable def tail_outputs (xs : List Bool) :
    EvalsToInTime tailProgram.machine.step (tailCfg xs) (some (tailEnd (discardPrefix xs)))
      (xs.length+1) := by
  induction xs using List.twoStepInduction with
  | nil => exact one_step tail_step_nil
  | singleton b =>
    cases b with
    | false => exact time_mono (one_step (tail_step_false [])) (by decide)
    | true => exact step_then (tail_step_true []) (one_step tail_step_nil)
  | cons_cons b c xs ih _ihc =>
    cases b with
    | false => exact time_mono (one_step (tail_step_false (c::xs))) (by simp)
    | true =>
      have hh := step_then (tail_step_true (c::xs)) ih
      exact time_mono hh (by simp)

noncomputable def discardPrefix_computes : PolyComputes discardPrefix where
  program := tailProgram
  time := Polynomial.X+1
  outputs xs := by
    simpa only [TM2OutputsInTime,Option.map_some,tail_initial,tail_final,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] using tail_outputs xs

def twoStacks (xs ys : List Bool) : Stacks Bool := fun k => cond k ys xs

@[simp] lemma twoStacks_false (xs ys : List Bool) : twoStacks xs ys false = xs := rfl
@[simp] lemma twoStacks_true (xs ys : List Bool) : twoStacks xs ys true = ys := rfl

lemma twoStacks_update_false (xs ys zs : List Bool) :
    Function.update (twoStacks xs ys) false zs = twoStacks zs ys := by
  funext b
  cases b <;> rfl

lemma twoStacks_update_true (xs ys zs : List Bool) :
    Function.update (twoStacks xs ys) true zs = twoStacks xs zs := by
  funext b
  cases b <;> rfl

lemma twoStacks_pure_false (xs : List Bool) :
    Function.update (fun _ : Bool => []) false xs = twoStacks xs [] := by
  funext b
  cases b <;> rfl

lemma twoStacks_pure_true (xs : List Bool) :
    Function.update (fun _ : Bool => []) true xs = twoStacks [] xs := by
  funext b
  cases b <;> rfl

abbrev reverseProgram : Program where
  K := Bool
  input := false
  output := true
  Label := Unit
  main := ()
  State := Option Bool
  initial := none
  code _ := .pop false (fun _ b => b)
    (.branch Option.isSome
      (.push true (fun b => b.getD false) (.load (fun _ => none) (.goto (fun _ => ()))))
      (.load (fun _ => none) .halt))

def reverseCfg (xs ys : List Bool) : reverseProgram.machine.Cfg :=
  ⟨some (),none,twoStacks xs ys⟩
def reverseEnd (ys : List Bool) : reverseProgram.machine.Cfg :=
  ⟨none,none,twoStacks [] ys⟩

lemma reverse_initial (xs : List Bool) : initList reverseProgram.machine xs = reverseCfg xs [] := by
  exact (initList_bool reverseProgram xs).trans
    (congrArg (fun stk : Stacks Bool => (⟨some (),none,stk⟩ : reverseProgram.machine.Cfg))
      (twoStacks_pure_false xs))

lemma reverse_final (xs : List Bool) : haltList reverseProgram.machine xs = reverseEnd xs := by
  exact (haltList_bool reverseProgram xs).trans
    (congrArg (fun stk : Stacks Bool => (⟨none,none,stk⟩ : reverseProgram.machine.Cfg))
      (twoStacks_pure_true xs))

lemma reverse_step_nil (ys : List Bool) :
    reverseProgram.machine.step (reverseCfg [] ys) = some (reverseEnd ys) := by
  simp [FinTM2.step,reverseCfg,reverseEnd,reverseProgram,TM2.step,TM2.stepAux,twoStacks_update_false]


lemma reverse_step_cons (b : Bool) (xs ys : List Bool) :
    reverseProgram.machine.step (reverseCfg (b::xs) ys) = some (reverseCfg xs (b::ys)) := by
  simp [FinTM2.step,reverseCfg,reverseProgram,TM2.step,TM2.stepAux,
    twoStacks_update_false,twoStacks_update_true]


noncomputable def reverse_outputs (xs ys : List Bool) :
    EvalsToInTime reverseProgram.machine.step (reverseCfg xs ys) (some (reverseEnd (xs.reverse++ys)))
      (xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact one_step (reverse_step_nil ys)
  | cons b xs ih =>
    have hh := step_then (reverse_step_cons b xs ys) (ih (b::ys))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using hh

noncomputable def reverse_computes : PolyComputes List.reverse where
  program := reverseProgram
  time := Polynomial.X+1
  outputs xs := by
    simpa only [List.append_nil,TM2OutputsInTime,Option.map_some,reverse_initial,reverse_final,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] using reverse_outputs xs []

end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2

def extractPrefix : List Bool → List Bool
  | true :: b :: bits => b :: extractPrefix bits
  | _ => []

lemma extractPrefix_pair (x y : List Bool) :
    extractPrefix (x.flatMap (fun b => [true,b]) ++ [false] ++ y) = x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simpa only [List.flatMap_cons,List.cons_append,List.nil_append,extractPrefix] using congrArg (List.cons b) ih

abbrev headProgram : Program where
  K := Bool
  input := false
  output := true
  Label := Bool
  main := false
  State := Option Bool
  initial := none
  code l := if l then
    .pop false (fun _ b => b)
      (.branch Option.isSome
        (.load (fun _ => none) (.goto (fun _ => true)))
        (.load (fun _ => none) .halt))
    else
    .pop false (fun _ b => b)
      (.branch (fun s => decide (s = some true))
        (.pop false (fun _ b => b)
          (.branch Option.isSome
            (.push true (fun b => b.getD false) (.load (fun _ => none) (.goto (fun _ => false))))
            (.load (fun _ => none) .halt)))
        (.load (fun _ => none) (.goto (fun _ => true))))

def headCfg (l : Bool) (xs ys : List Bool) : headProgram.machine.Cfg :=
  ⟨some l,none,twoStacks xs ys⟩
def headEnd (ys : List Bool) : headProgram.machine.Cfg :=
  ⟨none,none,twoStacks [] ys⟩

lemma head_initial (xs : List Bool) : initList headProgram.machine xs = headCfg false xs [] := by
  exact (initList_bool headProgram xs).trans
    (congrArg (fun stk : Stacks Bool => (⟨some false,none,stk⟩ : headProgram.machine.Cfg))
      (twoStacks_pure_false xs))

lemma head_final (xs : List Bool) : haltList headProgram.machine xs = headEnd xs := by
  exact (haltList_bool headProgram xs).trans
    (congrArg (fun stk : Stacks Bool => (⟨none,none,stk⟩ : headProgram.machine.Cfg))
      (twoStacks_pure_true xs))

lemma head_clear_nil (ys : List Bool) :
    headProgram.machine.step (headCfg true [] ys) = some (headEnd ys) := by
  simp [FinTM2.step,headCfg,headEnd,headProgram,TM2.step,TM2.stepAux,twoStacks_update_false]


lemma head_clear_cons (b : Bool) (xs ys : List Bool) :
    headProgram.machine.step (headCfg true (b::xs) ys) = some (headCfg true xs ys) := by
  simp [FinTM2.step,headCfg,headProgram,TM2.step,TM2.stepAux,twoStacks_update_false]


noncomputable def head_clear_outputs (xs ys : List Bool) :
    EvalsToInTime headProgram.machine.step (headCfg true xs ys) (some (headEnd ys)) (xs.length+1) := by
  induction xs with
  | nil => exact one_step (head_clear_nil ys)
  | cons b xs ih => exact step_then (head_clear_cons b xs ys) ih

lemma head_step_nil (ys : List Bool) :
    headProgram.machine.step (headCfg false [] ys) = some (headCfg true [] ys) := by
  simp [FinTM2.step,headCfg,headProgram,TM2.step,TM2.stepAux,twoStacks_update_false]


lemma head_step_one (ys : List Bool) :
    headProgram.machine.step (headCfg false [true] ys) = some (headEnd ys) := by
  simp [FinTM2.step,headCfg,headEnd,headProgram,TM2.step,TM2.stepAux,twoStacks_update_false]


lemma head_step_false (xs ys : List Bool) :
    headProgram.machine.step (headCfg false (false::xs) ys) = some (headCfg true xs ys) := by
  simp [FinTM2.step,headCfg,headProgram,TM2.step,TM2.stepAux,twoStacks_update_false]


lemma head_step_true (b : Bool) (xs ys : List Bool) :
    headProgram.machine.step (headCfg false (true::b::xs) ys) = some (headCfg false xs (b::ys)) := by
  simp [FinTM2.step,headCfg,headProgram,TM2.step,TM2.stepAux,twoStacks_update_false,twoStacks_update_true]


noncomputable def head_outputs (xs ys : List Bool) :
    EvalsToInTime headProgram.machine.step (headCfg false xs ys)
      (some (headEnd ((extractPrefix xs).reverse++ys))) (xs.length+2) := by
  induction xs using List.twoStepInduction generalizing ys with
  | nil => exact step_then (head_step_nil ys) (one_step (head_clear_nil ys))
  | singleton b =>
    cases b with
    | false => exact time_mono (step_then (head_step_false [] ys) (head_clear_outputs [] ys)) (by decide)
    | true => exact time_mono (one_step (head_step_one ys)) (by decide)
  | cons_cons b c xs ih _ =>
    cases b with
    | false =>
      exact time_mono (step_then (head_step_false (c::xs) ys) (head_clear_outputs (c::xs) ys)) (by simp)
    | true =>
      have hh := step_then (head_step_true c xs ys) (ih (c::ys))
      simp only [extractPrefix,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp)

noncomputable def extractReverse_computes : PolyComputes (fun xs => (extractPrefix xs).reverse) where
  program := headProgram
  time := Polynomial.X+2
  outputs xs := by
    simpa only [TM2OutputsInTime,Option.map_some,head_initial,head_final,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,List.append_nil] using head_outputs xs []

noncomputable def extractPrefix_computes : PolyComputes extractPrefix := by
  have hh := extractReverse_computes.comp reverse_computes
  simpa only [Function.comp_def,List.reverse_reverse] using hh

end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine

noncomputable def PolyComputes.reencode {α β : Type} {f : α → β} {g : List Bool → List Bool}
    (h : PolyComputes g) (ea : α → List Bool) (eb : β → List Bool)
    (he : ∀ x, g (ea x) = eb (f x)) : Turing.TapePoly ea eb f where
  tm := h.program.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := h.time
  outputsFun x := by simpa [he x] using h.outputs (ea x)

noncomputable def inputProjection : Turing.TapePoly pairBits id Prod.fst :=
  extractPrefix_computes.reencode pairBits id (fun p => extractPrefix_pair p.1 p.2)

noncomputable def randomProjection : Turing.TapePoly pairBits id Prod.snd :=
  discardPrefix_computes.reencode pairBits id (fun p => discardPrefix_pair p.1 p.2)

lemma pairBits_length (p : List Bool × List Bool) :
    (pairBits p).length = 2*p.1.length+1+p.2.length := by
  rcases p with ⟨x,y⟩
  induction x with
  | nil => simp [pairBits,Nat.add_comm]
  | cons b xs ih =>
    simp only [pairBits,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons] at ih ⊢
    omega

end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2

def frameStacks {K L : Type} (s : Stacks K) (t : Stacks L) : Stacks (K⊕L) := Sum.elim s t

@[simp] lemma frameStacks_inl {K L : Type} (s : Stacks K) (t : Stacks L) (k : K) :
    frameStacks s t (.inl k)=s k := rfl

@[simp] lemma frameStacks_inr {K L : Type} (s : Stacks K) (t : Stacks L) (k : L) :
    frameStacks s t (.inr k)=t k := rfl

lemma frameStacks_update {K L : Type} [DecidableEq K] [DecidableEq L]
    (s : Stacks K) (t : Stacks L) (k : K) (xs : List Bool) :
    frameStacks (Function.update s k xs) t = Function.update (frameStacks s t) (.inl k) xs := by
  funext i
  cases i <;> simp [frameStacks,Function.update_apply]

lemma stepAux_frame {K L A B S T : Type} [DecidableEq K] [DecidableEq L]
    (el : A → B) (es : S → T) (rs : T → S) (h : ∀ s,rs (es s)=s)
    (ret : Option B) (q : TM2.Stmt (fun _ : K => Bool) A S)
    (s : S) (stk : Stacks K) (extra : Stacks L) :
    TM2.stepAux (renameStmt (Function.Embedding.inl) el es rs ret q) (es s)
      (frameStacks stk extra) =
    ⟨(TM2.stepAux q s stk).l.elim ret (fun a => some (el a)),
      es (TM2.stepAux q s stk).var,frameStacks (TM2.stepAux q s stk).stk extra⟩ := by
  induction q generalizing s stk with
  | push k f q ih =>
    simpa only [renameStmt,TM2.stepAux,h,Function.Embedding.inl_apply,frameStacks_inl,
      ←frameStacks_update] using ih s (Function.update stk k (f s::stk k))
  | peek k f q ih =>
    simpa only [renameStmt,TM2.stepAux,h,Function.Embedding.inl_apply,frameStacks_inl] using
      ih (f s (stk k).head?) stk
  | pop k f q ih =>
    simpa only [renameStmt,TM2.stepAux,h,Function.Embedding.inl_apply,frameStacks_inl,
      ←frameStacks_update] using ih (f s (stk k).head?) (Function.update stk k (stk k).tail)
  | load f q ih => simpa only [renameStmt,TM2.stepAux,h] using ih (f s) stk
  | branch f q r ihq ihr =>
    simp only [renameStmt,TM2.stepAux,h]
    cases f s <;> simp only [Bool.cond_false,Bool.cond_true]
    · exact ihr _ _
    · exact ihq _ _
  | goto f => simp only [renameStmt,TM2.stepAux,h,Option.elim_some]
  | halt => cases ret <;> rfl

lemma extractPrefix_length (bits : List Bool) : (extractPrefix bits).length≤bits.length := by
  induction bits using List.twoStepInduction with
  | nil => simp [extractPrefix]
  | singleton b => cases b <;> simp [extractPrefix]
  | cons_cons b c bits ih _ =>
    cases b <;> simp only [extractPrefix,List.length_cons,List.length_nil] <;> omega

namespace MapLeft
variable (p : Program)

abbrev Stack := p.K ⊕ Fin 2
abbrev Label := p.Label ⊕ Fin 4
abbrev State := p.State × Option Bool

def mapStacks (s : Stacks p.K) (a b : List Bool) : Stacks (Stack p) := frameStacks s ![a,b]
@[simp] lemma stacks_left (s : Stacks p.K) (a b : List Bool) (k : p.K) :
    mapStacks p s a b (.inl k)=s k := rfl
@[simp] lemma stacks_zero (s : Stacks p.K) (a b : List Bool) :
    mapStacks p s a b (.inr 0)=a := rfl
@[simp] lemma stacks_one (s : Stacks p.K) (a b : List Bool) :
    mapStacks p s a b (.inr 1)=b := rfl
lemma updLeft (s : Stacks p.K) (a b t : List Bool) (k : p.K) :
    Function.update (mapStacks p s a b) (.inl k) t=mapStacks p (Function.update s k t) a b :=
  (frameStacks_update _ _ _ _).symm
lemma upd0 (s : Stacks p.K) (a b t : List Bool) :
    Function.update (mapStacks p s a b) (.inr 0) t=mapStacks p s t b := by
  funext i
  cases i with
  | inl k => simp [mapStacks]
  | inr k => fin_cases k <;> simp [mapStacks]
lemma upd1 (s : Stacks p.K) (a b t : List Bool) :
    Function.update (mapStacks p s a b) (.inr 1) t=mapStacks p s a t := by
  funext i
  cases i with
  | inl k => simp [mapStacks]
  | inr k => fin_cases k <;> simp [mapStacks]

abbrev program : Program where
  K := Stack p
  input := .inr 1
  output := .inr 1
  Label := Label p
  main := .inr 0
  State := State p
  initial := (p.initial,none)
  code l := match l with
    | .inl i => renameStmt Function.Embedding.inl Sum.inl (fun s => (s,none)) Prod.fst
        (some (.inr 2)) (p.code i)
    | .inr i => if i=0 then
        .pop (.inr 1) (fun s b => (s.1,b))
          (.branch (fun s => decide (s.2=some true))
            (.pop (.inr 1) (fun s b => (s.1,b))
              (.branch (fun s => s.2.isSome)
                (.push (.inr 0) (fun s => s.2.getD false)
                  (.load (fun _ => (p.initial,none)) (.goto (fun _ => .inr 0))))
                (.load (fun _ => (p.initial,none)) (.goto (fun _ => .inr 1)))))
            (.load (fun _ => (p.initial,none)) (.goto (fun _ => .inr 1))))
      else if i=1 then
        .pop (.inr 0) (fun s b => (s.1,b))
          (.branch (fun s => s.2.isSome)
            (.push (.inl p.input) (fun s => s.2.getD false)
              (.load (fun _ => (p.initial,none)) (.goto (fun _ => .inr 1))))
            (.load (fun _ => (p.initial,none)) (.goto (fun _ => .inl p.main))))
      else if i=2 then
        .pop (.inl p.output) (fun s b => (s.1,b))
          (.branch (fun s => s.2.isSome)
            (.push (.inr 0) (fun s => s.2.getD false)
              (.load (fun _ => (p.initial,none)) (.goto (fun _ => .inr 2))))
            (.push (.inr 1) (fun _ => false)
              (.load (fun _ => (p.initial,none)) (.goto (fun _ => .inr 3)))))
      else
        .pop (.inr 0) (fun s b => (s.1,b))
          (.branch (fun s => s.2.isSome)
            (.push (.inr 1) (fun s => s.2.getD false)
              (.push (.inr 1) (fun _ => true)
                (.load (fun _ => (p.initial,none)) (.goto (fun _ => .inr 3)))))
            (.load (fun _ => (p.initial,none)) .halt))

def pure (k : p.K) (xs : List Bool) : Stacks p.K := Function.update (fun _ => []) k xs
lemma pure_at (k : p.K) (xs : List Bool) : pure p k xs k=xs := by simp [pure]
lemma pure_update (k : p.K) (xs ys : List Bool) :
    Function.update (pure p k xs) k ys=pure p k ys := Function.update_idem ..
lemma pure_nil (k : p.K) : pure p k []=fun _ => [] := by simp [pure]

def cfg (l : Label p) (s : Stacks p.K) (a b : List Bool) : (program p).machine.Cfg :=
  ⟨some l,(p.initial,none),mapStacks p s a b⟩
def done (ys : List Bool) : (program p).machine.Cfg :=
  ⟨none,(p.initial,none),mapStacks p (fun _ => []) [] ys⟩

def runCfg (ys : List Bool) (c : p.machine.Cfg) : (program p).machine.Cfg :=
  ⟨c.l.elim (some (.inr 2)) (fun l => some (.inl l)),(c.var,none),mapStacks p c.stk [] ys⟩

lemma run_step (ys : List Bool) (s t : p.machine.Cfg) (h : p.machine.step s=some t) :
    (program p).machine.step (runCfg p ys s)=some (runCfg p ys t) := by
  rcases s with ⟨l,v,stk⟩
  cases l with
  | none => simp only [FinTM2.step,TM2.step] at h; contradiction
  | some l =>
    simp only [FinTM2.step,TM2.step] at h
    have ht := Option.some.inj h
    subst t
    change some (TM2.stepAux (renameStmt Function.Embedding.inl Sum.inl (fun s => (s,none))
      Prod.fst (some (.inr 2)) (p.code l)) (v,none) (frameStacks stk ![[],ys]))=_
    rw [stepAux_frame _ _ _ (fun _ => rfl)]
    rfl

lemma parse_nil (a : List Bool) :
    (program p).machine.step (cfg p (.inr 0) (fun _=>[]) a [])=
      some (cfg p (.inr 1) (fun _=>[]) a []) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd1]
lemma parse_false (xs a : List Bool) :
    (program p).machine.step (cfg p (.inr 0) (fun _=>[]) a (false::xs))=
      some (cfg p (.inr 1) (fun _=>[]) a xs) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd1]
lemma parse_one (a : List Bool) :
    (program p).machine.step (cfg p (.inr 0) (fun _=>[]) a [true])=
      some (cfg p (.inr 1) (fun _=>[]) a []) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd1]
lemma parse_true (b : Bool) (xs a : List Bool) :
    (program p).machine.step (cfg p (.inr 0) (fun _=>[]) a (true::b::xs))=
      some (cfg p (.inr 0) (fun _=>[]) (b::a) xs) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0,upd1]
lemma restore_nil (xs ys : List Bool) :
    (program p).machine.step (cfg p (.inr 1) (pure p p.input xs) [] ys)=
      some (cfg p (.inl p.main) (pure p p.input xs) [] ys) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0]
lemma restore_cons (b : Bool) (a xs ys : List Bool) :
    (program p).machine.step (cfg p (.inr 1) (pure p p.input xs) (b::a) ys)=
      some (cfg p (.inr 1) (pure p p.input (b::xs)) a ys) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0,updLeft,pure_at,pure_update]
lemma reverse_nil (a ys : List Bool) :
    (program p).machine.step (cfg p (.inr 2) (pure p p.output []) a ys)=
      some (cfg p (.inr 3) (fun _=>[]) a (false::ys)) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,updLeft,upd1,pure_nil]
lemma reverse_cons (b : Bool) (xs a ys : List Bool) :
    (program p).machine.step (cfg p (.inr 2) (pure p p.output (b::xs)) a ys)=
      some (cfg p (.inr 2) (pure p p.output xs) (b::a) ys) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,updLeft,upd0,pure_at,pure_update]
lemma encode_nil (ys : List Bool) :
    (program p).machine.step (cfg p (.inr 3) (fun _=>[]) [] ys)=some (done p ys) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,done,upd0]
lemma encode_cons (b : Bool) (xs ys : List Bool) :
    (program p).machine.step (cfg p (.inr 3) (fun _=>[]) (b::xs) ys)=
      some (cfg p (.inr 3) (fun _=>[]) xs (true::b::ys)) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0,upd1]

end MapLeft
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2
noncomputable def eval_trans {S : Type} {f : S → Option S} {s t : S} {z : Option S} {m n : ℕ}
    (h1 : EvalsToInTime f s (some t) m) (h2 : EvalsToInTime f t z n) : EvalsToInTime f s z (n+m) := by
  refine ⟨⟨h2.steps+h1.steps,?_⟩,Nat.add_le_add h2.steps_le_m h1.steps_le_m⟩
  change (fun s : Option S => s.bind f)^[h2.steps+h1.steps] (some s) = z
  have e1 : (fun s : Option S => s.bind f)^[h1.steps] (some s) = some t := h1.evals_in_steps
  have e2 : (fun s : Option S => s.bind f)^[h2.steps] (some t) = z := h2.evals_in_steps
  rw [Function.iterate_add_apply,e1,e2]

namespace MapLeft
variable (p : Program)

noncomputable def parse_phase (bits a : List Bool) :
    EvalsToInTime (program p).machine.step (cfg p (.inr 0) (fun _=>[]) a bits)
      (some (cfg p (.inr 1) (fun _=>[]) ((extractPrefix bits).reverse++a) (discardPrefix bits)))
      (bits.length+1) := by
  induction bits using List.twoStepInduction generalizing a with
  | nil => exact one_step (parse_nil p a)
  | singleton b =>
    cases b with
    | false => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.length_cons,List.length_nil] using
        time_mono (one_step (parse_false p [] a)) (by decide : 1≤2)
    | true => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.length_cons,List.length_nil] using
        time_mono (one_step (parse_one p a)) (by decide : 1≤2)
  | cons_cons b c bits ih _ =>
    cases b with
    | false => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append] using
        time_mono (one_step (parse_false p (c::bits) a)) (by simp : 1≤(false::c::bits).length+1)
    | true =>
      have hh := step_then (parse_true p c bits a) (ih (c::a))
      simp only [extractPrefix,discardPrefix,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp)

noncomputable def restore_phase (a xs ys : List Bool) :
    EvalsToInTime (program p).machine.step (cfg p (.inr 1) (pure p p.input xs) a ys)
      (some (cfg p (.inl p.main) (pure p p.input (a.reverse++xs)) [] ys)) (a.length+1) := by
  induction a generalizing xs with
  | nil => exact one_step (restore_nil p xs ys)
  | cons b a ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using step_then (restore_cons p b a xs ys) (ih (b::xs))

noncomputable def reverse_phase (xs a ys : List Bool) :
    EvalsToInTime (program p).machine.step (cfg p (.inr 2) (pure p p.output xs) a ys)
      (some (cfg p (.inr 3) (fun _=>[]) (xs.reverse++a) (false::ys))) (xs.length+1) := by
  induction xs generalizing a with
  | nil => exact one_step (reverse_nil p a ys)
  | cons b xs ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using step_then (reverse_cons p b xs a ys) (ih (b::a))

noncomputable def encode_phase (xs ys : List Bool) :
    EvalsToInTime (program p).machine.step (cfg p (.inr 3) (fun _=>[]) xs ys)
      (some (done p (xs.reverse.flatMap (fun b => [true,b])++ys))) (xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact one_step (encode_nil p ys)
  | cons b xs ih =>
    simpa only [List.length_cons,List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      step_then (encode_cons p b xs ys) (ih (true::b::ys))

lemma initial (xs : List Bool) : initList (program p).machine xs=cfg p (.inr 0) (fun _=>[]) [] xs := by
  rw [initList_bool]
  congr 1
  have he : (fun _ : Stack p => ([] : List Bool))=mapStacks p (fun _=>[]) [] [] := by
    funext i
    cases i with
    | inl k => rfl
    | inr k => fin_cases k <;> rfl
  rw [he,upd1]
lemma final (xs : List Bool) : haltList (program p).machine xs=done p xs := by
  rw [haltList_bool]
  congr 1
  have he : (fun _ : Stack p => ([] : List Bool))=mapStacks p (fun _=>[]) [] [] := by
    funext i
    cases i with
    | inl k => rfl
    | inr k => fin_cases k <;> rfl
  rw [he,upd1]
lemma run_initial (xs ys : List Bool) :
    runCfg p ys (initList p.machine xs)=cfg p (.inl p.main) (pure p p.input xs) [] ys := by
  rw [initList_bool]
  rfl
lemma run_final (xs ys : List Bool) :
    runCfg p ys (haltList p.machine xs)=cfg p (.inr 2) (pure p p.output xs) [] ys := by
  rw [haltList_bool]
  rfl

noncomputable def outputs (bits out : List Bool) (n : ℕ)
    (h : TM2OutputsInTime p.machine (extractPrefix bits) (some out) n) :
    TM2OutputsInTime (program p).machine bits (some (pairBits (out,discardPrefix bits)))
      (n+2*bits.length+2*out.length+4) := by
  let xs := extractPrefix bits
  let ys := discardPrefix bits
  have hparse := parse_phase p bits []
  simp only [List.append_nil] at hparse
  have hrestore := restore_phase p xs.reverse [] ys
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at hrestore
  rw [pure_nil] at hrestore
  have hrun : EvalsToInTime (program p).machine.step
      (runCfg p ys (initList p.machine xs)) (some (runCfg p ys (haltList p.machine out))) n := by
    refine ⟨⟨h.steps,?_⟩,h.steps_le_m⟩
    exact iterate_transfer _ _ (runCfg p ys) (run_step p ys) h.steps _ _ h.evals_in_steps
  rw [run_initial,run_final] at hrun
  have hreverse := reverse_phase p out [] ys
  simp only [List.append_nil] at hreverse
  have hencode := encode_phase p out.reverse (false::ys)
  simp only [List.reverse_reverse,List.length_reverse] at hencode
  have hh := eval_trans hparse (eval_trans hrestore (eval_trans hrun (eval_trans hreverse hencode)))
  simp only [TM2OutputsInTime,Option.map_some,initial,final,pairBits,List.append_assoc,List.cons_append,List.nil_append]
  apply time_mono hh
  have hl : xs.length≤bits.length := extractPrefix_length bits
  omega

end MapLeft

noncomputable def PolyComputes.mapLeft {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun bits => pairBits (f (extractPrefix bits),discardPrefix bits)) where
  program := MapLeft.program hf.program
  time := hf.time+2*Polynomial.X+2*(Polynomial.X+hf.time*Polynomial.C hf.program.maxPush)+4
  outputs bits := by
    have hh := MapLeft.outputs hf.program bits (f (extractPrefix bits))
      (hf.time.eval (extractPrefix bits).length) (hf.outputs (extractPrefix bits))
    have hx := extractPrefix_length bits
    have ho := hf.program.output_length (hf.outputs (extractPrefix bits))
    have ht := polynomial_monotone hf.time hx
    apply time_mono hh
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_C]
    nlinarith

end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2
namespace ProductBits

def store (a b c : List Bool) : Stacks (Fin 3) := ![a,b,c]
@[simp] lemma store0 (a b c : List Bool) : store a b c 0=a := rfl
@[simp] lemma store1 (a b c : List Bool) : store a b c 1=b := rfl
@[simp] lemma store2 (a b c : List Bool) : store a b c 2=c := rfl
lemma upd0 (a b c t : List Bool) : Function.update (store a b c) 0 t=store t b c := by
  funext i; fin_cases i <;> simp [store]
lemma upd1 (a b c t : List Bool) : Function.update (store a b c) 1 t=store a t c := by
  funext i; fin_cases i <;> simp [store]
lemma upd2 (a b c t : List Bool) : Function.update (store a b c) 2 t=store a b t := by
  funext i; fin_cases i <;> simp [store]

abbrev program (duplicate : Bool) : Program where
  K := Fin 3
  input := 0
  output := 0
  Label := Fin 4
  main := 0
  State := Option Bool
  initial := none
  code l := if l=0 then
    if duplicate then
      .pop 0 (fun _ b => b)
        (.branch Option.isSome
          (.push 1 (fun s => s.getD false)
            (.push 2 (fun s => s.getD false)
              (.load (fun _=>none) (.goto (fun _=>0)))))
          (.load (fun _=>none) (.goto (fun _=>2))))
    else
      .pop 0 (fun _ b => b)
        (.branch (fun s => decide (s=some true))
          (.pop 0 (fun _ b => b)
            (.branch Option.isSome
              (.push 1 (fun s => s.getD false) (.load (fun _=>none) (.goto (fun _=>0))))
              (.load (fun _=>none) (.goto (fun _=>1)))))
          (.load (fun _=>none) (.goto (fun _=>1))))
    else if l=1 then
      .pop 0 (fun _ b => b)
        (.branch Option.isSome
          (.push 2 (fun s => s.getD false) (.load (fun _=>none) (.goto (fun _=>1))))
          (.load (fun _=>none) (.goto (fun _=>2))))
    else if l=2 then
      .pop 1 (fun _ b => b)
        (.branch Option.isSome
          (.push 0 (fun s => s.getD false) (.load (fun _=>none) (.goto (fun _=>2))))
          (.push 0 (fun _=>false) (.load (fun _=>none) (.goto (fun _=>3)))))
    else
      .pop 2 (fun _ b => b)
        (.branch Option.isSome
          (.push 0 (fun s=>s.getD false)
            (.push 0 (fun _=>true) (.load (fun _=>none) (.goto (fun _=>3)))))
          (.load (fun _=>none) .halt))

def cfg (mode : Bool) (l : Fin 4) (a b c : List Bool) : (program mode).machine.Cfg :=
  ⟨some l,none,store a b c⟩
def done (mode : Bool) (out : List Bool) : (program mode).machine.Cfg :=
  ⟨none,none,store out [] []⟩
lemma copy_nil (b c : List Bool) :
    (program true).machine.step (cfg true 0 [] b c)=some (cfg true 2 [] b c) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0]
lemma copy_cons (x : Bool) (a b c : List Bool) :
    (program true).machine.step (cfg true 0 (x::a) b c)=some (cfg true 0 a (x::b) (x::c)) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0,upd1,upd2]
lemma parse_nil (b : List Bool) :
    (program false).machine.step (cfg false 0 [] b [])=some (cfg false 1 [] b []) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0]
lemma parse_false (a b : List Bool) :
    (program false).machine.step (cfg false 0 (false::a) b [])=some (cfg false 1 a b []) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0]
lemma parse_one (b : List Bool) :
    (program false).machine.step (cfg false 0 [true] b [])=some (cfg false 1 [] b []) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0]
lemma parse_true (x : Bool) (a b : List Bool) :
    (program false).machine.step (cfg false 0 (true::x::a) b [])=some (cfg false 0 a (x::b) []) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0,upd1]
lemma reverse_nil (mode : Bool) (b c : List Bool) :
    (program mode).machine.step (cfg mode 1 [] b c)=some (cfg mode 2 [] b c) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0]
lemma reverse_cons (mode x : Bool) (a b c : List Bool) :
    (program mode).machine.step (cfg mode 1 (x::a) b c)=some (cfg mode 1 a b (x::c)) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0,upd2]
lemma restore_nil (mode : Bool) (a c : List Bool) :
    (program mode).machine.step (cfg mode 2 a [] c)=some (cfg mode 3 (false::a) [] c) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd1,upd0]
lemma restore_cons (mode x : Bool) (a b c : List Bool) :
    (program mode).machine.step (cfg mode 2 a (x::b) c)=some (cfg mode 2 (x::a) b c) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd1,upd0]
lemma encode_nil (mode : Bool) (a : List Bool) :
    (program mode).machine.step (cfg mode 3 a [] [])=some (done mode a) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,done,upd2]
lemma encode_cons (mode x : Bool) (a c : List Bool) :
    (program mode).machine.step (cfg mode 3 a [] (x::c))=some (cfg mode 3 (true::x::a) [] c) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd2,upd0]

noncomputable def copy_phase (a b c : List Bool) :
    EvalsToInTime (program true).machine.step (cfg true 0 a b c)
      (some (cfg true 2 [] (a.reverse++b) (a.reverse++c))) (a.length+1) := by
  induction a generalizing b c with
  | nil => exact one_step (copy_nil b c)
  | cons x a ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using step_then (copy_cons x a b c) (ih (x::b) (x::c))

noncomputable def parse_phase (a b : List Bool) :
    EvalsToInTime (program false).machine.step (cfg false 0 a b [])
      (some (cfg false 1 (discardPrefix a) ((extractPrefix a).reverse++b) [])) (a.length+1) := by
  induction a using List.twoStepInduction generalizing b with
  | nil => exact one_step (parse_nil b)
  | singleton x =>
    cases x with
    | false => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.length_cons,List.length_nil] using
        time_mono (one_step (parse_false [] b)) (by decide : 1≤2)
    | true => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.length_cons,List.length_nil] using
        time_mono (one_step (parse_one b)) (by decide : 1≤2)
  | cons_cons x y a ih _ =>
    cases x with
    | false => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append] using
        time_mono (one_step (parse_false (y::a) b)) (by simp : 1≤(false::y::a).length+1)
    | true =>
      have hh := step_then (parse_true y a b) (ih (y::b))
      simp only [extractPrefix,discardPrefix,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp)

noncomputable def reverse_phase (mode : Bool) (a b c : List Bool) :
    EvalsToInTime (program mode).machine.step (cfg mode 1 a b c)
      (some (cfg mode 2 [] b (a.reverse++c))) (a.length+1) := by
  induction a generalizing c with
  | nil => exact one_step (reverse_nil mode b c)
  | cons x a ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using step_then (reverse_cons mode x a b c) (ih (x::c))

noncomputable def restore_phase (mode : Bool) (a b c : List Bool) :
    EvalsToInTime (program mode).machine.step (cfg mode 2 a b c)
      (some (cfg mode 3 (false::(b.reverse++a)) [] c)) (b.length+1) := by
  induction b generalizing a with
  | nil => exact one_step (restore_nil mode a c)
  | cons x b ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using step_then (restore_cons mode x a b c) (ih (x::a))

noncomputable def encode_phase (mode : Bool) (a c : List Bool) :
    EvalsToInTime (program mode).machine.step (cfg mode 3 a [] c)
      (some (done mode (c.reverse.flatMap (fun b=>[true,b])++a))) (c.length+1) := by
  induction c generalizing a with
  | nil => exact one_step (encode_nil mode a)
  | cons x c ih =>
    simpa only [List.length_cons,List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      step_then (encode_cons mode x a c) (ih (true::x::a))

lemma initial (mode : Bool) (xs : List Bool) : initList (program mode).machine xs=cfg mode 0 xs [] [] := by
  rw [initList_bool]
  congr 1
  funext i; fin_cases i <;> simp [program,store]
lemma final (mode : Bool) (xs : List Bool) : haltList (program mode).machine xs=done mode xs := by
  rw [haltList_bool]
  congr 1
  funext i; fin_cases i <;> simp [program,store]

noncomputable def duplicate_computes : PolyComputes (fun xs => pairBits (xs,xs)) where
  program := program true
  time := 3*Polynomial.X+3
  outputs xs := by
    have h1 := copy_phase xs [] []
    have h2 := restore_phase true [] xs.reverse xs.reverse
    have h3 := encode_phase true (false::xs) xs.reverse
    simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h1 h2 h3
    have hh := eval_trans h1 (eval_trans h2 h3)
    simp only [TM2OutputsInTime,Option.map_some,initial,final,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_X,pairBits,List.append_assoc,List.cons_append,List.nil_append]
    exact time_mono hh (by omega)

lemma projections_length (xs : List Bool) :
    (extractPrefix xs).length≤xs.length ∧ (discardPrefix xs).length≤xs.length := by
  induction xs using List.twoStepInduction with
  | nil => simp [extractPrefix,discardPrefix]
  | singleton b => cases b <;> simp [extractPrefix,discardPrefix]
  | cons_cons b c xs ih _ => cases b <;> simp only [extractPrefix,discardPrefix,List.length_cons,List.length_nil] <;> omega

noncomputable def swap_computes : PolyComputes (fun xs => pairBits (discardPrefix xs,extractPrefix xs)) where
  program := program false
  time := 4*Polynomial.X+4
  outputs xs := by
    let a := extractPrefix xs
    let b := discardPrefix xs
    have h1 := parse_phase xs []
    have h2 := reverse_phase false b a.reverse []
    have h3 := restore_phase false [] a.reverse b.reverse
    have h4 := encode_phase false (false::a) b.reverse
    simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h1 h2 h3 h4
    have hh := eval_trans h1 (eval_trans h2 (eval_trans h3 h4))
    simp only [TM2OutputsInTime,Option.map_some,initial,final,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_X,pairBits,List.append_assoc,List.cons_append,List.nil_append]
    apply time_mono hh
    have hp := projections_length xs
    change a.length≤xs.length ∧ b.length≤xs.length at hp
    omega

end ProductBits

noncomputable def PolyComputes.pair {f g : List Bool → List Bool}
    (hf : PolyComputes f) (hg : PolyComputes g) : PolyComputes (fun xs=>pairBits (f xs,g xs)) := by
  have h := (((ProductBits.duplicate_computes.comp hf.mapLeft).comp ProductBits.swap_computes).comp
    hg.mapLeft).comp ProductBits.swap_computes
  simpa only [Function.comp_def,pairBits,extractPrefix_pair,discardPrefix_pair] using h

end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2

namespace BinaryArithmetic

def value : List Bool → ℕ
  | [] => 0
  | b::bs => b.toNat+2*value bs

def sumBit (c x y : Bool) : Bool := xor (xor c x) y
def carryBit (c x y : Bool) : Bool := (c && x) || (c && y) || (x && y)

lemma fullAdder (c x y : Bool) :
    (sumBit c x y).toNat+2*(carryBit c x y).toNat=c.toNat+x.toNat+y.toNat := by
  cases c <;> cases x <;> cases y <;> rfl

def add : Bool → List Bool → List Bool → List Bool
  | c,[],[] => if c then [true] else []
  | c,x::xs,[] => sumBit c x false :: add (carryBit c x false) xs []
  | c,[],y::ys => sumBit c false y :: add (carryBit c false y) [] ys
  | c,x::xs,y::ys => sumBit c x y :: add (carryBit c x y) xs ys
termination_by _ xs ys => xs.length+ys.length

lemma value_add (c : Bool) (xs ys : List Bool) :
    value (add c xs ys)=value xs+value ys+c.toNat := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [add,value]
    | cons y ys ih =>
      simp only [add,value,ih]
      have he := fullAdder c false y
      simp only [Bool.toNat_false] at he
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [add,value,ih]
      have he := fullAdder c x false
      simp only [Bool.toNat_false] at he
      omega
    | cons y ys =>
      simp only [add,value,ih]
      have he := fullAdder c x y
      omega

lemma value_bits (n : ℕ) : value n.bits=n := by
  induction n using Nat.binaryRec' with
  | z => simp [value]
  | f b n h ih =>
    rw [Nat.bits_append_bit n b h,value,ih]
    cases b <;> simp [Nat.bit,Nat.add_comm]

def triStacks (x y z : List Bool) : Stacks (Fin 3) := ![x,y,z]

@[simp] lemma stacks_zero (x y z : List Bool) : triStacks x y z 0=x := rfl
@[simp] lemma stacks_one (x y z : List Bool) : triStacks x y z 1=y := rfl
@[simp] lemma stacks_two (x y z : List Bool) : triStacks x y z 2=z := rfl

lemma update_zero (x y z t : List Bool) :
    Function.update (triStacks x y z) 0 t=triStacks t y z := by
  funext i
  fin_cases i <;> simp [triStacks]
lemma update_one (x y z t : List Bool) :
    Function.update (triStacks x y z) 1 t=triStacks x t z := by
  funext i
  fin_cases i <;> simp [triStacks]
lemma update_two (x y z t : List Bool) :
    Function.update (triStacks x y z) 2 t=triStacks x y t := by
  funext i
  fin_cases i <;> simp [triStacks]

abbrev addProgram : Program where
  K := Fin 3
  input := 0
  output := 1
  Label := Fin 3
  main := 0
  State := Bool × Option Bool × Option Bool
  initial := (false,none,none)
  code l := if l=0 then
    .pop 0 (fun s b => (s.1,b,none))
      (.branch (fun s => decide (s.2.1=some true))
        (.pop 0 (fun s b => (s.1,b,none))
          (.branch (fun s => s.2.1.isSome)
            (.push 1 (fun s => s.2.1.getD false)
              (.load (fun _ => (false,none,none)) (.goto (fun _ => 0))))
            (.load (fun _ => (false,none,none)) (.goto (fun _ => 1)))))
        (.load (fun _ => (false,none,none)) (.goto (fun _ => 1))))
    else if l=1 then
      .pop 1 (fun s b => (s.1,b,none))
        (.branch (fun s => s.2.1.isSome)
          (.push 2 (fun s => s.2.1.getD false)
            (.load (fun _ => (false,none,none)) (.goto (fun _ => 1))))
          (.load (fun _ => (false,none,none)) (.goto (fun _ => 2))))
    else
      .pop 2 (fun s b => (s.1,b,none))
        (.pop 0 (fun s b => (s.1,s.2.1,b))
          (.branch (fun s => s.2.1.isSome || s.2.2.isSome)
            (.push 1 (fun s => sumBit s.1 (s.2.1.getD false) (s.2.2.getD false))
              (.load (fun s => (carryBit s.1 (s.2.1.getD false) (s.2.2.getD false),none,none))
                (.goto (fun _ => 2))))
            (.branch Prod.fst
              (.push 1 (fun _ => true) (.load (fun _ => (false,none,none)) .halt))
              (.load (fun _ => (false,none,none)) .halt))))

def cfg (l : Fin 3) (c : Bool) (x y z : List Bool) : addProgram.machine.Cfg :=
  ⟨some l,(c,none,none),triStacks x y z⟩
def done (ys : List Bool) : addProgram.machine.Cfg :=
  ⟨none,(false,none,none),triStacks [] ys []⟩

lemma add_initial (xs : List Bool) : initList addProgram.machine xs=cfg 0 false xs [] [] := by
  rw [initList_bool]
  congr 1
  funext i
  fin_cases i <;> simp [addProgram,triStacks]

lemma add_final (xs : List Bool) : haltList addProgram.machine xs=done xs := by
  rw [haltList_bool]
  congr 1
  funext i
  fin_cases i <;> simp [addProgram,triStacks]

lemma parse_nil (ys : List Bool) :
    addProgram.machine.step (cfg 0 false [] ys [])=some (cfg 1 false [] ys []) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero]

lemma parse_one (ys : List Bool) :
    addProgram.machine.step (cfg 0 false [true] ys [])=some (cfg 1 false [] ys []) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero]

lemma parse_false (xs ys : List Bool) :
    addProgram.machine.step (cfg 0 false (false::xs) ys [])=some (cfg 1 false xs ys []) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero]

lemma parse_true (b : Bool) (xs ys : List Bool) :
    addProgram.machine.step (cfg 0 false (true::b::xs) ys [])=some (cfg 0 false xs (b::ys) []) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero,update_one]


lemma rev_nil (xs zs : List Bool) :
    addProgram.machine.step (cfg 1 false xs [] zs)=some (cfg 2 false xs [] zs) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_one]

lemma rev_cons (b : Bool) (xs ys zs : List Bool) :
    addProgram.machine.step (cfg 1 false xs (b::ys) zs)=some (cfg 1 false xs ys (b::zs)) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_one,update_two]


lemma sum_nil (c : Bool) (zs : List Bool) :
    addProgram.machine.step (cfg 2 c [] zs [])=some (done ((if c then [true] else [])++zs)) := by
  cases c <;> simp [FinTM2.step,cfg,done,addProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]


lemma sum_cons_nil (c x : Bool) (xs zs : List Bool) :
    addProgram.machine.step (cfg 2 c [] zs (x::xs))=
      some (cfg 2 (carryBit c x false) [] (sumBit c x false::zs) xs) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]

lemma sum_nil_cons (c y : Bool) (ys zs : List Bool) :
    addProgram.machine.step (cfg 2 c (y::ys) zs [])=
      some (cfg 2 (carryBit c false y) ys (sumBit c false y::zs) []) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]

lemma sum_cons_cons (c x y : Bool) (xs ys zs : List Bool) :
    addProgram.machine.step (cfg 2 c (y::ys) zs (x::xs))=
      some (cfg 2 (carryBit c x y) ys (sumBit c x y::zs) xs) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]


noncomputable def sum_outputs (c : Bool) (xs ys zs : List Bool) :
    EvalsToInTime addProgram.machine.step (cfg 2 c ys zs xs)
      (some (done ((add c xs ys).reverse++zs))) (xs.length+ys.length+1) := by
  induction xs generalizing c ys zs with
  | nil =>
    induction ys generalizing c zs with
    | nil =>
      cases c with
      | false => simpa [add] using one_step (sum_nil false zs)
      | true => simpa [add] using one_step (sum_nil true zs)
    | cons y ys ih =>
      have hh := step_then (sum_nil_cons c y ys zs) (ih (carryBit c false y) (sumBit c false y::zs))
      simpa only [add,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        List.length_nil,Nat.zero_add] using hh
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hh := step_then (sum_cons_nil c x xs zs) (ih (carryBit c x false) [] (sumBit c x false::zs))
      simpa only [add,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        List.length_nil,Nat.add_zero] using hh
    | cons y ys =>
      have hh := step_then (sum_cons_cons c x y xs ys zs) (ih (carryBit c x y) ys (sumBit c x y::zs))
      simp only [add,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp; omega)

noncomputable def rev_outputs (xs ys zs : List Bool) :
    EvalsToInTime addProgram.machine.step (cfg 1 false xs ys zs)
      (some (done ((add false (ys.reverse++zs) xs).reverse)))
        (ys.length+(ys.length+zs.length)+xs.length+2) := by
  induction ys generalizing zs with
  | nil =>
    have hh := step_then (rev_nil xs zs) (sum_outputs false zs xs [])
    simpa only [List.reverse_nil,List.nil_append,List.append_nil,List.length_nil,Nat.zero_add,Nat.add_assoc]
      using hh
  | cons b ys ih =>
    have hh := step_then (rev_cons b xs ys zs) (ih (b::zs))
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
    exact time_mono hh (by simp; omega)

noncomputable def parse_outputs (xs ys : List Bool) :
    EvalsToInTime addProgram.machine.step (cfg 0 false xs ys [])
      (some (done ((add false ((extractPrefix xs).reverse++ys).reverse (discardPrefix xs)).reverse)))
        (2*xs.length+2*ys.length+3) := by
  induction xs using List.twoStepInduction generalizing ys with
  | nil =>
    have hh := step_then (parse_nil ys) (rev_outputs [] ys [])
    simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.append_nil,
      List.length_nil,Nat.add_zero,Nat.zero_add] using time_mono hh (by simp; omega)
  | singleton b =>
    cases b with
    | false =>
      have hh := step_then (parse_false [] ys) (rev_outputs [] ys [])
      simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.append_nil,List.length_nil,List.length_singleton] using
        time_mono hh (by simp; omega)
    | true =>
      have hh := step_then (parse_one ys) (rev_outputs [] ys [])
      simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.append_nil,List.length_nil,List.length_singleton] using
        time_mono hh (by simp; omega)
  | cons_cons b c xs ih _ =>
    cases b with
    | false =>
      have hh := step_then (parse_false (c::xs) ys) (rev_outputs (c::xs) ys [])
      simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.append_nil] using
        time_mono hh (by simp; omega)
    | true =>
      have hh := step_then (parse_true c xs ys) (ih (c::ys))
      simp only [extractPrefix,discardPrefix,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp; omega)

noncomputable def addReverse_computes : PolyComputes (fun xs =>
    (add false (extractPrefix xs) (discardPrefix xs)).reverse) where
  program := addProgram
  time := 2*Polynomial.X+3
  outputs xs := by
    simpa only [TM2OutputsInTime,Option.map_some,add_initial,add_final,List.append_nil,
      List.reverse_reverse,List.length_nil,Nat.mul_zero,Nat.add_zero,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X] using parse_outputs xs []

end BinaryArithmetic
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2
namespace BinaryArithmetic

lemma value_append (xs ys : List Bool) : value (xs++ys)=value xs+2^xs.length*value ys := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih => simp only [List.cons_append,value,ih,List.length_cons,pow_succ]; ring

lemma value_append_true_pos (xs : List Bool) : 0<value (xs++[true]) := by
  rw [value_append]
  simp only [value,Bool.toNat_true,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  have hh : 0<2^xs.length := pow_pos (by norm_num) _
  omega

lemma bits_value_append_true (xs : List Bool) : (value (xs++[true])).bits=xs++[true] := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    simp only [List.cons_append,value]
    have he (n : ℕ) : b.toNat+2*n=Nat.bit b n := by cases b <;> simp [Nat.bit,Nat.add_comm]
    rw [he,Nat.bits_append_bit _ _ (fun h => (value_append_true_pos xs).ne' h |>.elim),ih]

lemma bits_value_reverse (xs : List Bool) :
    (value xs.reverse).bits=(xs.dropWhile (fun b => !b)).reverse := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    cases b with
    | false => simpa [List.reverse_cons,value_append,value] using ih
    | true => simpa using bits_value_append_true xs.reverse

def normalize (xs : List Bool) : List Bool :=
  (xs.reverse.dropWhile (fun b => !b)).reverse

lemma normalize_eq_bits (xs : List Bool) : normalize xs=(value xs).bits := by
  simpa only [List.reverse_reverse,normalize] using (bits_value_reverse xs.reverse).symm

lemma normalize_add (n m : ℕ) : normalize (add false n.bits m.bits)=(n+m).bits := by
  rw [normalize_eq_bits,value_add,value_bits,value_bits]
  rfl

abbrev trimProgram : Program where
  K := Unit
  input := ()
  output := ()
  Label := Unit
  main := ()
  State := Option Bool
  initial := none
  code _ := .pop () (fun _ b => b)
    (.branch (fun s => decide (s=some false))
      (.load (fun _ => none) (.goto (fun _ => ())))
      (.branch Option.isSome
        (.push () (fun _ => true) (.load (fun _ => none) .halt))
        (.load (fun _ => none) .halt)))

def trimCfg (xs : List Bool) : trimProgram.machine.Cfg := ⟨some (),none,fun _ => xs⟩
def trimDone (xs : List Bool) : trimProgram.machine.Cfg := ⟨none,none,fun _ => xs⟩

lemma trim_initial (xs : List Bool) : initList trimProgram.machine xs=trimCfg xs := by
  rw [initList_bool]
  congr 1
lemma trim_final (xs : List Bool) : haltList trimProgram.machine xs=trimDone xs := by
  rw [haltList_bool]
  congr 1
lemma trim_nil : trimProgram.machine.step (trimCfg [])=some (trimDone []) := by
  simp [FinTM2.step,trimCfg,trimDone,trimProgram,TM2.step,TM2.stepAux,unit_update]

lemma trim_false (xs : List Bool) :
    trimProgram.machine.step (trimCfg (false::xs))=some (trimCfg xs) := by
  simp [FinTM2.step,trimCfg,trimProgram,TM2.step,TM2.stepAux,unit_update]

lemma trim_true (xs : List Bool) :
    trimProgram.machine.step (trimCfg (true::xs))=some (trimDone (true::xs)) := by
  simp [FinTM2.step,trimCfg,trimDone,trimProgram,TM2.step,TM2.stepAux,unit_update]


noncomputable def trim_outputs (xs : List Bool) :
    EvalsToInTime trimProgram.machine.step (trimCfg xs)
      (some (trimDone (xs.dropWhile (fun b => !b)))) (xs.length+1) := by
  induction xs with
  | nil => exact one_step trim_nil
  | cons b xs ih =>
    cases b with
    | false => simpa using step_then (trim_false xs) ih
    | true => simpa using time_mono (one_step (trim_true xs)) (by omega : 1≤(true::xs).length+1)

noncomputable def trim_computes : PolyComputes (fun xs => xs.dropWhile (fun b => !b)) where
  program := trimProgram
  time := Polynomial.X+1
  outputs xs := by
    simpa only [TM2OutputsInTime,Option.map_some,trim_initial,trim_final,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one] using trim_outputs xs

noncomputable def add_computes : PolyComputes (fun xs =>
    normalize (add false (extractPrefix xs) (discardPrefix xs))) := by
  have hh := (addReverse_computes.comp trim_computes).comp reverse_computes
  exact hh

noncomputable def addition : Turing.TapePoly
    (fun p : ℕ×ℕ => pairBits (p.1.bits,p.2.bits)) Nat.bits (fun p => p.1+p.2) :=
  add_computes.reencode _ _ (fun p => by
    simp only [pairBits,extractPrefix_pair,discardPrefix_pair,normalize_add])

end BinaryArithmetic
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2
namespace BinarySubtraction
open BinaryArithmetic

def borrowBit (c x y : Bool) : Bool := ((!x) && (c || y)) || (c && y)

lemma fullSubtractor (c x y : Bool) :
    (sumBit c x y).toNat+y.toNat+c.toNat=x.toNat+2*(borrowBit c x y).toNat := by
  cases c <;> cases x <;> cases y <;> rfl

def difference : Bool → List Bool → List Bool → List Bool × Bool
  | c,[],[] => ([],c)
  | c,x::xs,[] => let r := difference (borrowBit c x false) xs []
    (sumBit c x false::r.1,r.2)
  | c,[],y::ys => let r := difference (borrowBit c false y) [] ys
    (sumBit c false y::r.1,r.2)
  | c,x::xs,y::ys => let r := difference (borrowBit c x y) xs ys
    (sumBit c x y::r.1,r.2)
termination_by _ xs ys => xs.length+ys.length

lemma difference_length (c : Bool) (xs ys : List Bool) :
    (difference c xs ys).1.length=max xs.length ys.length := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => simp only [difference,List.length_nil,Nat.max_self]
    | cons y ys ih => simp only [difference,List.length_cons,ih,List.length_nil,Nat.zero_max]
  | cons x xs ih =>
    cases ys with
    | nil => simp only [difference,List.length_cons,ih,List.length_nil,Nat.max_zero]
    | cons y ys => simp only [difference,List.length_cons,ih,max_add_add_right]

lemma value_lt (xs : List Bool) : value xs<2^xs.length := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    cases b <;> simp only [value,List.length_cons,pow_succ,Bool.toNat_true,Bool.toNat_false] <;> omega

lemma difference_balance (c : Bool) (xs ys : List Bool) :
    value (difference c xs ys).1+value ys+c.toNat=
      value xs+2^(max xs.length ys.length)*(difference c xs ys).2.toNat := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => simp [difference,value]
    | cons y ys ih =>
      have h := ih (borrowBit c false y)
      have hs := fullSubtractor c false y
      simp only [difference,value,List.length_cons,List.length_nil,Nat.zero_max,pow_succ] at ⊢
      simp only [List.length_nil,Nat.zero_max,value,Bool.toNat_false] at h hs
      nlinarith
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h := ih (borrowBit c x false) []
      have hs := fullSubtractor c x false
      simp only [difference,value,List.length_cons,List.length_nil,Nat.max_zero,pow_succ] at ⊢
      simp only [List.length_nil,Nat.max_zero,value,Bool.toNat_false] at h hs
      nlinarith
    | cons y ys =>
      have h := ih (borrowBit c x y) ys
      have hs := fullSubtractor c x y
      simp only [difference,value,List.length_cons,max_add_add_right,pow_succ] at ⊢
      nlinarith

def subtract (xs ys : List Bool) : List Bool :=
  let r := difference false xs ys
  if r.2 then [] else r.1

lemma value_subtract (xs ys : List Bool) : value (subtract xs ys)=value xs-value ys := by
  have h := difference_balance false xs ys
  have hb := value_lt (difference false xs ys).1
  rw [difference_length] at hb
  simp only [Bool.toNat_false,Nat.add_zero] at h
  dsimp only [subtract]
  split_ifs with hc
  · simp only [hc,Bool.toNat_true,Nat.mul_one] at h
    simp only [value]
    omega
  · have he : (difference false xs ys).2=false := Bool.eq_false_of_not_eq_true hc
    simp only [he,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at h
    omega

lemma borrow_iff_lt (xs ys : List Bool) :
    (difference false xs ys).2=true ↔ value xs<value ys := by
  have h := difference_balance false xs ys
  have hb := value_lt (difference false xs ys).1
  rw [difference_length] at hb
  cases he : (difference false xs ys).2 <;> simp only [he,Bool.toNat_true,Bool.toNat_false,
    Nat.mul_zero,Nat.mul_one,Nat.add_zero,Bool.false_eq_true,true_iff,false_iff] at h ⊢ <;> omega

lemma normalize_subtract (x y : ℕ) : normalize (subtract x.bits y.bits)=(x-y).bits := by
  rw [normalize_eq_bits,value_subtract,value_bits,value_bits]

end BinarySubtraction
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2
namespace BinarySubtraction
open BinaryArithmetic

abbrev subProgram : Program where
  K := Fin 3
  input := 0
  output := 1
  Label := Fin 4
  main := 0
  State := Bool × Option Bool × Option Bool
  initial := (false,none,none)
  code l := if l=0 then
    .pop 0 (fun s b => (s.1,b,none))
      (.branch (fun s => decide (s.2.1=some true))
        (.pop 0 (fun s b => (s.1,b,none))
          (.branch (fun s => s.2.1.isSome)
            (.push 1 (fun s => s.2.1.getD false)
              (.load (fun _ => (false,none,none)) (.goto (fun _ => 0))))
            (.load (fun _ => (false,none,none)) (.goto (fun _ => 1)))))
        (.load (fun _ => (false,none,none)) (.goto (fun _ => 1))))
    else if l=1 then
      .pop 1 (fun s b => (s.1,b,none))
        (.branch (fun s => s.2.1.isSome)
          (.push 2 (fun s => s.2.1.getD false)
            (.load (fun _ => (false,none,none)) (.goto (fun _ => 1))))
          (.load (fun _ => (false,none,none)) (.goto (fun _ => 2))))
    else if l=2 then
      .pop 2 (fun s b => (s.1,b,none))
        (.pop 0 (fun s b => (s.1,s.2.1,b))
          (.branch (fun s => s.2.1.isSome || s.2.2.isSome)
            (.push 1 (fun s => sumBit s.1 (s.2.1.getD false) (s.2.2.getD false))
              (.load (fun s => (borrowBit s.1 (s.2.1.getD false) (s.2.2.getD false),none,none))
                (.goto (fun _ => 2))))
            (.branch Prod.fst
              (.load (fun _ => (false,none,none)) (.goto (fun _ => 3)))
              (.load (fun _ => (false,none,none)) .halt))))
    else
      .pop 1 (fun s b => (s.1,b,none))
        (.branch (fun s => s.2.1.isSome)
          (.load (fun _ => (false,none,none)) (.goto (fun _ => 3)))
          (.load (fun _ => (false,none,none)) .halt))

def cfg (l : Fin 4) (c : Bool) (x y z : List Bool) : subProgram.machine.Cfg :=
  ⟨some l,(c,none,none),triStacks x y z⟩
def done (ys : List Bool) : subProgram.machine.Cfg :=
  ⟨none,(false,none,none),triStacks [] ys []⟩

lemma sub_initial (xs : List Bool) : initList subProgram.machine xs=cfg 0 false xs [] [] := by
  rw [initList_bool]
  congr 1
  funext i
  fin_cases i <;> simp [subProgram,triStacks]

lemma sub_final (xs : List Bool) : haltList subProgram.machine xs=done xs := by
  rw [haltList_bool]
  congr 1
  funext i
  fin_cases i <;> simp [subProgram,triStacks]

lemma parse_nil (ys : List Bool) :
    subProgram.machine.step (cfg 0 false [] ys [])=some (cfg 1 false [] ys []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero]

lemma parse_one (ys : List Bool) :
    subProgram.machine.step (cfg 0 false [true] ys [])=some (cfg 1 false [] ys []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero]

lemma parse_false (xs ys : List Bool) :
    subProgram.machine.step (cfg 0 false (false::xs) ys [])=some (cfg 1 false xs ys []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero]

lemma parse_true (b : Bool) (xs ys : List Bool) :
    subProgram.machine.step (cfg 0 false (true::b::xs) ys [])=some (cfg 0 false xs (b::ys) []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero,update_one]


lemma rev_nil (xs zs : List Bool) :
    subProgram.machine.step (cfg 1 false xs [] zs)=some (cfg 2 false xs [] zs) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_one]

lemma rev_cons (b : Bool) (xs ys zs : List Bool) :
    subProgram.machine.step (cfg 1 false xs (b::ys) zs)=some (cfg 1 false xs ys (b::zs)) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_one,update_two]


lemma clear_nil : subProgram.machine.step (cfg 3 false [] [] [])=some (done []) := by
  simp [FinTM2.step,cfg,done,subProgram,TM2.step,TM2.stepAux,update_one]

lemma clear_cons (b : Bool) (xs : List Bool) :
    subProgram.machine.step (cfg 3 false [] (b::xs) [])=some (cfg 3 false [] xs []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_one]


noncomputable def clear_outputs (xs : List Bool) :
    EvalsToInTime subProgram.machine.step (cfg 3 false [] xs []) (some (done [])) (xs.length+1) := by
  induction xs with
  | nil => exact one_step clear_nil
  | cons b xs ih => simpa only [List.length_cons,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
        (step_then (clear_cons b xs) ih)

lemma sum_nil_false (zs : List Bool) :
    subProgram.machine.step (cfg 2 false [] zs [])=some (done zs) := by
  simp [FinTM2.step,cfg,done,subProgram,TM2.step,TM2.stepAux,update_zero,update_two]

lemma sum_nil_true (zs : List Bool) :
    subProgram.machine.step (cfg 2 true [] zs [])=some (cfg 3 false [] zs []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero,update_two]

lemma sum_cons_nil (c x : Bool) (xs zs : List Bool) :
    subProgram.machine.step (cfg 2 c [] zs (x::xs))=
      some (cfg 2 (borrowBit c x false) [] (sumBit c x false::zs) xs) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]

lemma sum_nil_cons (c y : Bool) (ys zs : List Bool) :
    subProgram.machine.step (cfg 2 c (y::ys) zs [])=
      some (cfg 2 (borrowBit c false y) ys (sumBit c false y::zs) []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]

lemma sum_cons_cons (c x y : Bool) (xs ys zs : List Bool) :
    subProgram.machine.step (cfg 2 c (y::ys) zs (x::xs))=
      some (cfg 2 (borrowBit c x y) ys (sumBit c x y::zs) xs) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]


noncomputable def sum_outputs (c : Bool) (xs ys zs : List Bool) :
    EvalsToInTime subProgram.machine.step (cfg 2 c ys zs xs)
      (some (done (if (difference c xs ys).2 then [] else (difference c xs ys).1.reverse++zs)))
        (2*(xs.length+ys.length)+zs.length+2) := by
  induction xs generalizing c ys zs with
  | nil =>
    induction ys generalizing c zs with
    | nil =>
      cases c with
      | false => simpa only [difference,Bool.false_eq_true,ite_false,List.reverse_nil,List.nil_append,
          List.length_nil,Nat.add_zero,Nat.mul_zero,Nat.zero_add] using
          time_mono (one_step (sum_nil_false zs)) (by omega : 1≤zs.length+2)
      | true => simpa only [difference,ite_true,List.length_nil,Nat.add_zero,Nat.mul_zero,Nat.zero_add,
          Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
          step_then (sum_nil_true zs) (clear_outputs zs)
    | cons y ys ih =>
      have hh := step_then (sum_nil_cons c y ys zs) (ih (borrowBit c false y) (sumBit c false y::zs))
      simp only [difference,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp only [List.length_cons]; omega)
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hh := step_then (sum_cons_nil c x xs zs) (ih (borrowBit c x false) [] (sumBit c x false::zs))
      simp only [difference,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp only [List.length_cons]; omega)
    | cons y ys =>
      have hh := step_then (sum_cons_cons c x y xs ys zs) (ih (borrowBit c x y) ys (sumBit c x y::zs))
      simp only [difference,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp only [List.length_cons]; omega)

noncomputable def rev_outputs (xs ys zs : List Bool) :
    EvalsToInTime subProgram.machine.step (cfg 1 false xs ys zs)
      (some (done ((subtract (ys.reverse++zs) xs).reverse)))
        (3*ys.length+2*zs.length+2*xs.length+3) := by
  induction ys generalizing zs with
  | nil =>
    have hh := step_then (rev_nil xs zs) (sum_outputs false zs xs [])
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
    dsimp only [subtract]
    split_ifs with hc
    · simpa only [hc,ite_true,List.reverse_nil] using time_mono hh (by simp only [List.length_nil]; omega)
    · simpa only [hc,Bool.false_eq_true,ite_false,List.append_nil] using time_mono hh (by simp only [List.length_nil]; omega)
  | cons b ys ih =>
    have hh := step_then (rev_cons b xs ys zs) (ih (b::zs))
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
    exact time_mono hh (by simp only [List.length_cons]; omega)

noncomputable def parse_outputs (xs ys : List Bool) :
    EvalsToInTime subProgram.machine.step (cfg 0 false xs ys [])
      (some (done ((subtract ((extractPrefix xs).reverse++ys).reverse (discardPrefix xs)).reverse)))
        (4*xs.length+3*ys.length+4) := by
  induction xs using List.twoStepInduction generalizing ys with
  | nil =>
    have hh := step_then (parse_nil ys) (rev_outputs [] ys [])
    simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.append_nil,
      List.length_nil,Nat.add_zero,Nat.zero_add] using time_mono hh (by simp)
  | singleton b =>
    cases b with
    | false =>
      have hh := step_then (parse_false [] ys) (rev_outputs [] ys [])
      simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.append_nil,List.length_nil,List.length_singleton] using
        time_mono hh (by simp)
    | true =>
      have hh := step_then (parse_one ys) (rev_outputs [] ys [])
      simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.append_nil,List.length_nil,List.length_singleton] using
        time_mono hh (by simp)
  | cons_cons b c xs ih _ =>
    cases b with
    | false =>
      have hh := step_then (parse_false (c::xs) ys) (rev_outputs (c::xs) ys [])
      simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.append_nil] using
        time_mono hh (by simp only [List.length_nil,List.length_cons]; omega)
    | true =>
      have hh := step_then (parse_true c xs ys) (ih (c::ys))
      simp only [extractPrefix,discardPrefix,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp only [List.length_cons]; omega)

noncomputable def subtractReverse_computes : PolyComputes (fun xs =>
    (subtract (extractPrefix xs) (discardPrefix xs)).reverse) where
  program := subProgram
  time := 4*Polynomial.X+4
  outputs xs := by
    simpa only [TM2OutputsInTime,Option.map_some,sub_initial,sub_final,List.append_nil,
      List.reverse_reverse,List.length_nil,Nat.mul_zero,Nat.add_zero,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X] using parse_outputs xs []

noncomputable def subtract_computes : PolyComputes (fun xs =>
    normalize (subtract (extractPrefix xs) (discardPrefix xs))) :=
  (subtractReverse_computes.comp trim_computes).comp reverse_computes

noncomputable def subtraction : Turing.TapePoly
    (fun p : ℕ×ℕ => pairBits (p.1.bits,p.2.bits)) Nat.bits (fun p => p.1-p.2) :=
  subtract_computes.reencode _ _ (fun p => by
    simp only [pairBits,extractPrefix_pair,discardPrefix_pair,normalize_subtract])

end BinarySubtraction
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2

def pushWord {K L S : Type} (k : K) : List Bool → TM2.Stmt (fun _ : K=>Bool) L S → TM2.Stmt (fun _ : K=>Bool) L S
  | [],c => c
  | b::bs,c => pushWord k bs (.push k (fun _=>b) c)

lemma pushWord_step {K L S : Type} [DecidableEq K] (k : K) (bs : List Bool)
    (c : TM2.Stmt (fun _ : K=>Bool) L S) (v : S) (s : Stacks K) :
    TM2.stepAux (pushWord k bs c) v s=TM2.stepAux c v (Function.update s k (bs++s k)) := by
  induction bs generalizing c with
  | nil => simp only [pushWord,List.nil_append,Function.update_eq_self]
  | cons b bs ih =>
    rw [pushWord,ih]
    simp only [TM2.stepAux,Function.update_self,Function.update_idem,List.cons_append]

namespace FiniteFold
variable {Q : Type} [Fintype Q] (q₀ : Q) (next : Q → Bool → Q) (out : Q → List Bool)

abbrev program : Program where
  K := Unit
  input := ()
  output := ()
  Label := Option Q
  main := none
  State := Q × Option Bool
  initial := (q₀,none)
  code l := match l with
    | none => .pop () (fun q b=>(q.1,b))
      (.branch (fun q=>q.2.isSome)
        (.load (fun q=>(next q.1 (q.2.getD false),none)) (.goto (fun _=>none)))
        (.goto (fun q=>some q.1)))
    | some q => pushWord () (out q) (.load (fun _=>(q₀,none)) .halt)

def cfg (q : Q) (xs : List Bool) : (program q₀ next out).machine.Cfg :=
  ⟨some none,(q,none),fun _=>xs⟩
def finish (q : Q) : (program q₀ next out).machine.Cfg :=
  ⟨some (some q),(q,none),fun _=>[]⟩
def done (xs : List Bool) : (program q₀ next out).machine.Cfg :=
  ⟨none,(q₀,none),fun _=>xs⟩

lemma nil_step (q : Q) : (program q₀ next out).machine.step (cfg q₀ next out q [])=
    some (finish q₀ next out q) := by
  simp [FinTM2.step,program,cfg,finish,TM2.step,TM2.stepAux]

lemma cons_step (q : Q) (b : Bool) (xs : List Bool) :
    (program q₀ next out).machine.step (cfg q₀ next out q (b::xs))=
      some (cfg q₀ next out (next q b) xs) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,unit_update]

lemma finish_step (q : Q) : (program q₀ next out).machine.step (finish q₀ next out q)=
    some (done q₀ next out (out q)) := by
  simp [FinTM2.step,program,finish,done,TM2.step,pushWord_step,TM2.stepAux,unit_update]


noncomputable def outputs (q : Q) (xs : List Bool) :
    EvalsToInTime (program q₀ next out).machine.step (cfg q₀ next out q xs)
      (some (done q₀ next out (out (xs.foldl next q)))) (xs.length+2) := by
  induction xs generalizing q with
  | nil => exact step_then (nil_step q₀ next out q) (one_step (finish_step q₀ next out q))
  | cons b xs ih =>
    simpa only [List.foldl_cons,List.length_cons,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      step_then (cons_step q₀ next out q b xs) (ih (next q b))

lemma initial (xs : List Bool) : initList (program q₀ next out).machine xs=cfg q₀ next out q₀ xs := by
  rw [initList_bool]
  congr 1
lemma final (xs : List Bool) : haltList (program q₀ next out).machine xs=done q₀ next out xs := by
  rw [haltList_bool]
  congr 1

noncomputable def computes : PolyComputes (fun xs=>out (xs.foldl next q₀)) where
  program := program q₀ next out
  time := Polynomial.X+2
  outputs xs := by
    simpa only [TM2OutputsInTime,Option.map_some,initial,final,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_ofNat] using outputs q₀ next out q₀ xs

end FiniteFold

lemma fold_orElse (xs : List Bool) (q : Option Bool) :
    xs.foldl (fun q b=>q.orElse (fun _=>some b)) q=q.orElse (fun _=>xs.head?) := by
  induction xs generalizing q with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons,ih]
    cases q <;> simp

noncomputable def head_computes : PolyComputes (fun xs=>[xs.head?.getD false]) := by
  have hh := FiniteFold.computes (none : Option Bool) (fun q b=>q.orElse (fun _=>some b)) (fun q=>[q.getD false])
  simpa only [fold_orElse,Option.orElse_none] using hh

lemma fold_empty (xs : List Bool) (q : Bool) :
    xs.foldl (fun _ _=>false) q=if xs=[] then q else false := by
  induction xs generalizing q with
  | nil => simp
  | cons b xs ih => simp [ih]

noncomputable def isEmpty_computes : PolyComputes (fun xs=>[decide (xs=[])]) := by
  have hh := FiniteFold.computes true (fun _ _=>false) (fun q=>[q])
  simpa [fold_empty] using hh

end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2
namespace WordOperations

def store (xs ys : List Bool) : Stacks (Fin 2) := ![xs,ys]
@[simp] lemma store0 (xs ys : List Bool) : store xs ys 0=xs := rfl
@[simp] lemma store1 (xs ys : List Bool) : store xs ys 1=ys := rfl
lemma upd0 (xs ys zs : List Bool) : Function.update (store xs ys) 0 zs=store zs ys := by
  funext i; fin_cases i <;> simp [store]
lemma upd1 (xs ys zs : List Bool) : Function.update (store xs ys) 1 zs=store xs zs := by
  funext i; fin_cases i <;> simp [store]

abbrev appendProgram : Program where
  K := Fin 2
  input := 0
  output := 0
  Label := Bool
  main := false
  State := Option Bool
  initial := none
  code l := if l then
    .pop 1 (fun _ b=>b)
      (.branch Option.isSome
        (.push 0 (fun s=>s.getD false) (.load (fun _=>none) (.goto (fun _=>true))))
        (.load (fun _=>none) .halt))
    else
      .pop 0 (fun _ b=>b)
        (.branch (fun s=>decide (s=some true))
          (.pop 0 (fun _ b=>b)
            (.branch Option.isSome
              (.push 1 (fun s=>s.getD false) (.load (fun _=>none) (.goto (fun _=>false))))
              (.load (fun _=>none) (.goto (fun _=>true)))))
          (.load (fun _=>none) (.goto (fun _=>true))))

def cfg (l : Bool) (xs ys : List Bool) : appendProgram.machine.Cfg := ⟨some l,none,store xs ys⟩
def done (xs : List Bool) : appendProgram.machine.Cfg := ⟨none,none,store xs []⟩

lemma parse_nil (ys : List Bool) : appendProgram.machine.step (cfg false [] ys)=some (cfg true [] ys) := by
  simp [FinTM2.step,appendProgram,cfg,TM2.step,TM2.stepAux,upd0]
lemma parse_one (ys : List Bool) : appendProgram.machine.step (cfg false [true] ys)=some (cfg true [] ys) := by
  simp [FinTM2.step,appendProgram,cfg,TM2.step,TM2.stepAux,upd0]
lemma parse_false (xs ys : List Bool) : appendProgram.machine.step (cfg false (false::xs) ys)=some (cfg true xs ys) := by
  simp [FinTM2.step,appendProgram,cfg,TM2.step,TM2.stepAux,upd0]
lemma parse_true (b : Bool) (xs ys : List Bool) :
    appendProgram.machine.step (cfg false (true::b::xs) ys)=some (cfg false xs (b::ys)) := by
  simp [FinTM2.step,appendProgram,cfg,TM2.step,TM2.stepAux,upd0,upd1]
lemma restore_nil (xs : List Bool) : appendProgram.machine.step (cfg true xs [])=some (done xs) := by
  simp [FinTM2.step,appendProgram,cfg,done,TM2.step,TM2.stepAux,upd1]
lemma restore_cons (b : Bool) (xs ys : List Bool) :
    appendProgram.machine.step (cfg true xs (b::ys))=some (cfg true (b::xs) ys) := by
  simp [FinTM2.step,appendProgram,cfg,TM2.step,TM2.stepAux,upd0,upd1]

noncomputable def parse_phase (xs ys : List Bool) :
    EvalsToInTime appendProgram.machine.step (cfg false xs ys)
      (some (cfg true (discardPrefix xs) ((extractPrefix xs).reverse++ys))) (xs.length+1) := by
  induction xs using List.twoStepInduction generalizing ys with
  | nil => exact one_step (parse_nil ys)
  | singleton b =>
    cases b with
    | false => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.length_singleton] using
        time_mono (one_step (parse_false [] ys)) (by decide : 1≤2)
    | true => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.length_singleton] using
        time_mono (one_step (parse_one ys)) (by decide : 1≤2)
  | cons_cons b c xs ih _ =>
    cases b with
    | false => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append] using
        time_mono (one_step (parse_false (c::xs) ys)) (by simp : 1≤(false::c::xs).length+1)
    | true =>
      have hh := step_then (parse_true c xs ys) (ih (c::ys))
      simp only [extractPrefix,discardPrefix,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp)

noncomputable def restore_phase (xs ys : List Bool) :
    EvalsToInTime appendProgram.machine.step (cfg true xs ys)
      (some (done (ys.reverse++xs))) (ys.length+1) := by
  induction ys generalizing xs with
  | nil => exact one_step (restore_nil xs)
  | cons b ys ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using step_then (restore_cons b xs ys) (ih (b::xs))

lemma initial (xs : List Bool) : initList appendProgram.machine xs=cfg false xs [] := by
  rw [initList_bool]
  congr 1
  funext i; fin_cases i <;> simp [appendProgram,store]
lemma final (xs : List Bool) : haltList appendProgram.machine xs=done xs := by
  rw [haltList_bool]
  congr 1
  funext i; fin_cases i <;> simp [appendProgram,store]

noncomputable def append_computes : PolyComputes (fun xs=>extractPrefix xs++discardPrefix xs) where
  program := appendProgram
  time := 2*Polynomial.X+2
  outputs xs := by
    have h1 := parse_phase xs []
    have h2 := restore_phase (discardPrefix xs) (extractPrefix xs).reverse
    simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h1 h2
    have hh := eval_trans h1 h2
    simp only [TM2OutputsInTime,Option.map_some,initial,final,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    have hl := extractPrefix_length xs
    exact time_mono hh (by omega)

abbrev prefixProgram (b : Bool) : Program where
  K := Unit
  input := ()
  output := ()
  Label := Unit
  main := ()
  State := Unit
  initial := ()
  code _ := .push () (fun _=>b) .halt

noncomputable def prefix_computes (b : Bool) : PolyComputes (List.cons b) where
  program := prefixProgram b
  time := 1
  outputs xs := by
    simp only [TM2OutputsInTime,Option.map_some,Polynomial.eval_one]
    apply one_step
    simp [initList_bool,haltList_bool,FinTM2.step,prefixProgram,TM2.step,TM2.stepAux,unit_update]


abbrev tailProgram : Program where
  K := Unit
  input := ()
  output := ()
  Label := Unit
  main := ()
  State := Unit
  initial := ()
  code _ := .pop () (fun _ _=>()) .halt

noncomputable def tail_computes : PolyComputes (List.tail : List Bool → List Bool) where
  program := tailProgram
  time := 1
  outputs xs := by
    simp only [TM2OutputsInTime,Option.map_some,Polynomial.eval_one]
    apply one_step
    cases xs <;> simp [initList_bool,haltList_bool,FinTM2.step,tailProgram,TM2.step,TM2.stepAux,unit_update]


end WordOperations

noncomputable def PolyComputes.append {f g : List Bool → List Bool}
    (hf : PolyComputes f) (hg : PolyComputes g) : PolyComputes (fun xs=>f xs++g xs) := by
  have hh := (hf.pair hg).comp WordOperations.append_computes
  simpa only [Function.comp_def,pairBits,extractPrefix_pair,discardPrefix_pair] using hh

noncomputable def const_computes (ys : List Bool) : PolyComputes (fun _=>ys) := by
  have hh := FiniteFold.computes () (fun _ _=>()) (fun _=>ys)
  exact hh

end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine

section
open Turing
namespace BinarySubtraction
open BinaryArithmetic

lemma bits_eq_nil (n : ℕ) : n.bits=[] ↔ n=0 := by
  constructor
  · intro h
    have hh := value_bits n
    rw [h] at hh
    exact hh.symm
  · rintro rfl
    simp

noncomputable def le_computes : PolyComputes (fun xs=>
    [decide (value (extractPrefix xs)≤value (discardPrefix xs))]) := by
  have hh := subtract_computes.comp isEmpty_computes
  simpa only [Function.comp_def,normalize_eq_bits,value_subtract,bits_eq_nil,
    Nat.sub_eq_zero_iff_le] using hh

noncomputable def lessEqual : TapePoly
    (fun p : ℕ×ℕ=>pairBits (p.1.bits,p.2.bits)) (fun b:Bool=>[b]) (fun p=>decide (p.1≤p.2)) :=
  le_computes.reencode _ _ (fun p=>by
    simp only [pairBits,extractPrefix_pair,discardPrefix_pair,value_bits])

end BinarySubtraction
end
open Turing Turing.TM2
namespace WordSelection
open WordOperations

def choose (xs : List Bool) : List Bool :=
  if xs.head?=some true then extractPrefix xs.tail else discardPrefix xs.tail

abbrev program : Program where
  K := Fin 2
  input := 0
  output := 0
  Label := Fin 5
  main := 0
  State := Option Bool
  initial := none
  code l := if l=0 then
    .pop 0 (fun _ b=>b)
      (.branch (fun s=>decide (s=some true))
        (.load (fun _=>none) (.goto (fun _=>1)))
        (.load (fun _=>none) (.goto (fun _=>2))))
    else if l=1 then
      .pop 0 (fun _ b=>b)
        (.branch (fun s=>decide (s=some true))
          (.pop 0 (fun _ b=>b)
            (.branch Option.isSome
              (.push 1 (fun s=>s.getD false) (.load (fun _=>none) (.goto (fun _=>1))))
              (.load (fun _=>none) (.goto (fun _=>3)))))
          (.load (fun _=>none) (.goto (fun _=>3))))
    else if l=2 then
      .pop 0 (fun _ b=>b)
        (.branch (fun s=>decide (s=some true))
          (.pop 0 (fun _ b=>b)
            (.branch Option.isSome
              (.load (fun _=>none) (.goto (fun _=>2)))
              (.load (fun _=>none) .halt)))
          (.load (fun _=>none) .halt))
    else if l=3 then
      .pop 0 (fun _ b=>b)
        (.branch Option.isSome
          (.load (fun _=>none) (.goto (fun _=>3)))
          (.load (fun _=>none) (.goto (fun _=>4))))
    else
      .pop 1 (fun _ b=>b)
        (.branch Option.isSome
          (.push 0 (fun s=>s.getD false) (.load (fun _=>none) (.goto (fun _=>4))))
          (.load (fun _=>none) .halt))

def cfg (l : Fin 5) (xs ys : List Bool) : program.machine.Cfg := ⟨some l,none,store xs ys⟩
def done (xs : List Bool) : program.machine.Cfg := ⟨none,none,store xs []⟩

lemma start_true (xs : List Bool) : program.machine.step (cfg 0 (true::xs) [])=some (cfg 1 xs []) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,upd0]
lemma start_false (xs : List Bool) : program.machine.step (cfg 0 (false::xs) [])=some (cfg 2 xs []) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,upd0]
lemma start_nil : program.machine.step (cfg 0 [] [])=some (cfg 2 [] []) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,upd0]
lemma parse_nil (ys : List Bool) : program.machine.step (cfg 1 [] ys)=some (cfg 3 [] ys) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,upd0]
lemma parse_one (ys : List Bool) : program.machine.step (cfg 1 [true] ys)=some (cfg 3 [] ys) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,upd0]
lemma parse_false (xs ys : List Bool) : program.machine.step (cfg 1 (false::xs) ys)=some (cfg 3 xs ys) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,upd0]
lemma parse_true (b : Bool) (xs ys : List Bool) :
    program.machine.step (cfg 1 (true::b::xs) ys)=some (cfg 1 xs (b::ys)) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,upd0,upd1]
lemma discard_nil : program.machine.step (cfg 2 [] [])=some (done []) := by
  simp [FinTM2.step,program,cfg,done,TM2.step,TM2.stepAux,upd0]
lemma discard_one : program.machine.step (cfg 2 [true] [])=some (done []) := by
  simp [FinTM2.step,program,cfg,done,TM2.step,TM2.stepAux,upd0]
lemma discard_false (xs : List Bool) : program.machine.step (cfg 2 (false::xs) [])=some (done xs) := by
  simp [FinTM2.step,program,cfg,done,TM2.step,TM2.stepAux,upd0]
lemma discard_true (b : Bool) (xs : List Bool) :
    program.machine.step (cfg 2 (true::b::xs) [])=some (cfg 2 xs []) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,upd0]
lemma clear_nil (ys : List Bool) : program.machine.step (cfg 3 [] ys)=some (cfg 4 [] ys) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,upd0]
lemma clear_cons (b : Bool) (xs ys : List Bool) : program.machine.step (cfg 3 (b::xs) ys)=some (cfg 3 xs ys) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,upd0]
lemma restore_nil (xs : List Bool) : program.machine.step (cfg 4 xs [])=some (done xs) := by
  simp [FinTM2.step,program,cfg,done,TM2.step,TM2.stepAux,upd1]
lemma restore_cons (b : Bool) (xs ys : List Bool) : program.machine.step (cfg 4 xs (b::ys))=some (cfg 4 (b::xs) ys) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,upd0,upd1]

noncomputable def parse_phase (xs ys : List Bool) :
    EvalsToInTime program.machine.step (cfg 1 xs ys)
      (some (cfg 3 (discardPrefix xs) ((extractPrefix xs).reverse++ys))) (xs.length+1) := by
  induction xs using List.twoStepInduction generalizing ys with
  | nil => exact one_step (parse_nil ys)
  | singleton b =>
    cases b with
    | false => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.length_singleton] using
        time_mono (one_step (parse_false [] ys)) (by decide : 1≤2)
    | true => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.length_singleton] using
        time_mono (one_step (parse_one ys)) (by decide : 1≤2)
  | cons_cons b c xs ih _ =>
    cases b with
    | false => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append] using
        time_mono (one_step (parse_false (c::xs) ys)) (by simp : 1≤(false::c::xs).length+1)
    | true =>
      have hh := step_then (parse_true c xs ys) (ih (c::ys))
      simp only [extractPrefix,discardPrefix,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp)

noncomputable def restore_phase (xs ys : List Bool) :
    EvalsToInTime program.machine.step (cfg 4 xs ys)
      (some (done (ys.reverse++xs))) (ys.length+1) := by
  induction ys generalizing xs with
  | nil => exact one_step (restore_nil xs)
  | cons b ys ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using step_then (restore_cons b xs ys) (ih (b::xs))

noncomputable def discard_phase (xs : List Bool) :
    EvalsToInTime program.machine.step (cfg 2 xs []) (some (done (discardPrefix xs))) (xs.length+1) := by
  induction xs using List.twoStepInduction with
  | nil => exact one_step discard_nil
  | singleton b =>
    cases b with
    | false => simpa only [discardPrefix,List.length_singleton] using
        time_mono (one_step (discard_false [])) (by decide : 1≤2)
    | true => simpa only [discardPrefix,List.length_singleton] using
        time_mono (one_step discard_one) (by decide : 1≤2)
  | cons_cons b c xs ih _ =>
    cases b with
    | false => simpa only [discardPrefix] using
        time_mono (one_step (discard_false (c::xs))) (by simp : 1≤(false::c::xs).length+1)
    | true =>
      have hh := step_then (discard_true c xs) ih
      simp only [discardPrefix]
      exact time_mono hh (by simp)

noncomputable def clear_phase (xs ys : List Bool) :
    EvalsToInTime program.machine.step (cfg 3 xs ys) (some (cfg 4 [] ys)) (xs.length+1) := by
  induction xs with
  | nil => exact one_step (clear_nil ys)
  | cons b xs ih => simpa only [List.length_cons,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
        (step_then (clear_cons b xs ys) ih)

noncomputable def true_phase (xs : List Bool) :
    EvalsToInTime program.machine.step (cfg 1 xs []) (some (done (extractPrefix xs))) (3*xs.length+3) := by
  have h1 := parse_phase xs []
  have h2 := clear_phase (discardPrefix xs) (extractPrefix xs).reverse
  have h3 := restore_phase [] (extractPrefix xs).reverse
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h1 h3
  have hh := eval_trans h1 (eval_trans h2 h3)
  have hl := ProductBits.projections_length xs
  exact time_mono hh (by omega)

noncomputable def outputs (xs : List Bool) :
    EvalsToInTime program.machine.step (cfg 0 xs []) (some (done (choose xs))) (4*xs.length+4) := by
  cases xs with
  | nil =>
    have hh := step_then start_nil (one_step discard_nil)
    exact time_mono hh (by decide : 2≤4)
  | cons b xs =>
    cases b with
    | false =>
      have hh := step_then (start_false xs) (discard_phase xs)
      simpa only [choose,List.head?_cons,List.tail_cons,Option.some.injEq,Bool.false_eq_true,ite_false] using
        time_mono hh (by simp only [List.length_cons]; omega)
    | true =>
      have hh := step_then (start_true xs) (true_phase xs)
      simpa only [choose,List.head?_cons,List.tail_cons,ite_true] using
        time_mono hh (by simp only [List.length_cons]; omega)

lemma initial (xs : List Bool) : initList program.machine xs=cfg 0 xs [] := by
  rw [initList_bool]
  congr 1
  funext i; fin_cases i <;> simp [program,store]
lemma final (xs : List Bool) : haltList program.machine xs=done xs := by
  rw [haltList_bool]
  congr 1
  funext i; fin_cases i <;> simp [program,store]

noncomputable def choose_computes : PolyComputes choose where
  program := program
  time := 4*Polynomial.X+4
  outputs xs := by
    simpa only [TM2OutputsInTime,Option.map_some,initial,final,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X] using outputs xs

end WordSelection

noncomputable def PolyComputes.cond {p : List Bool → Bool} {f g : List Bool → List Bool}
    (hp : PolyComputes (fun xs=>[p xs])) (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun xs=>if p xs then f xs else g xs) := by
  have hh := (hp.append (hf.pair hg)).comp WordSelection.choose_computes
  simpa only [Function.comp_def,List.singleton_append,WordSelection.choose,List.head?_cons,
    List.tail_cons,Option.some.injEq,pairBits,extractPrefix_pair,discardPrefix_pair] using hh

noncomputable def id_computes : PolyComputes id := by
  have he : (List.reverse ∘ List.reverse : List Bool → List Bool) = id := by
    funext x
    exact List.reverse_reverse x
  rw [← he]
  exact reverse_computes.comp reverse_computes

end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2
namespace SameIO
variable (p : Program)

abbrev Stack := p.K ⊕ Unit

def baseStack : p.K ↪ Stack p := ⟨Sum.inl,Sum.inl_injective⟩
def firstStack : Bool ↪ Stack p where
  toFun b := cond b (Sum.inr ()) (Sum.inl p.output)
  inj' := by intro a b h; cases a <;> cases b <;> simp_all
def secondStack : Bool ↪ Stack p where
  toFun b := cond b (Sum.inl p.input) (Sum.inr ())
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

noncomputable abbrev program : Program where
  K := Stack p
  input := Sum.inl p.input
  output := Sum.inl p.input
  Label := p.Label ⊕ Bool
  main := Sum.inl p.main
  State := p.State × Option Bool
  initial := (p.initial,none)
  code l := match l with
    | .inl l => renameStmt (baseStack p) Sum.inl (fun s => (s,none)) Prod.fst
        (some (Sum.inr false)) (p.code l)
    | .inr false => renameStmt (firstStack p) (fun _ => Sum.inr false)
        (fun s => (p.initial,s)) Prod.snd (some (Sum.inr true)) (reverseProgram.code ())
    | .inr true => renameStmt (secondStack p) (fun _ => Sum.inr true)
        (fun s => (p.initial,s)) Prod.snd none (reverseProgram.code ())

noncomputable def baseCfg : p.machine.Cfg → (program p).machine.Cfg :=
  renameCfg (baseStack p) Sum.inl (fun s => (s,none)) (some (Sum.inr false))
noncomputable def firstCfg : reverseProgram.machine.Cfg → (program p).machine.Cfg :=
  renameCfg (firstStack p) (fun _ => Sum.inr false) (fun s => (p.initial,s)) (some (Sum.inr true))
noncomputable def secondCfg : reverseProgram.machine.Cfg → (program p).machine.Cfg :=
  renameCfg (secondStack p) (fun _ => Sum.inr true) (fun s => (p.initial,s)) none

lemma base_step (s t : p.machine.Cfg) (h : p.machine.step s = some t) :
    (program p).machine.step (baseCfg p s) = some (baseCfg p t) := by
  rcases s with ⟨l,v,stk⟩
  cases l with
  | none => simp only [FinTM2.step,TM2.step] at h; contradiction
  | some l =>
    simp only [FinTM2.step,TM2.step] at h
    have ht := Option.some.inj h
    subst t
    change some (TM2.stepAux (renameStmt (baseStack p) Sum.inl (fun s => (s,none)) Prod.fst
      (some (Sum.inr false)) (p.code l)) (v,none) (embedStacks (baseStack p) stk)) = _
    rw [stepAux_rename _ _ _ _ (fun _ => rfl)]
    rfl

lemma first_step (s t : reverseProgram.machine.Cfg) (h : reverseProgram.machine.step s = some t) :
    (program p).machine.step (firstCfg p s) = some (firstCfg p t) := by
  rcases s with ⟨l,v,stk⟩
  cases l with
  | none => simp only [FinTM2.step,TM2.step] at h; contradiction
  | some l =>
    cases l
    simp only [FinTM2.step,TM2.step] at h
    have ht := Option.some.inj h
    subst t
    change some (TM2.stepAux (renameStmt (firstStack p) (fun _ => Sum.inr false)
      (fun s => (p.initial,s)) Prod.snd (some (Sum.inr true)) (reverseProgram.code ()))
      (p.initial,v) (embedStacks (firstStack p) stk)) = _
    rw [stepAux_rename _ _ _ _ (fun _ => rfl)]
    rfl

lemma second_step (s t : reverseProgram.machine.Cfg) (h : reverseProgram.machine.step s = some t) :
    (program p).machine.step (secondCfg p s) = some (secondCfg p t) := by
  rcases s with ⟨l,v,stk⟩
  cases l with
  | none => simp only [FinTM2.step,TM2.step] at h; contradiction
  | some l =>
    cases l
    simp only [FinTM2.step,TM2.step] at h
    have ht := Option.some.inj h
    subst t
    change some (TM2.stepAux (renameStmt (secondStack p) (fun _ => Sum.inr true)
      (fun s => (p.initial,s)) Prod.snd none (reverseProgram.code ()))
      (p.initial,v) (embedStacks (secondStack p) stk)) = _
    rw [stepAux_rename _ _ _ _ (fun _ => rfl)]
    rfl

lemma base_initial (bits : List Bool) :
    baseCfg p (initList p.machine bits) = initList (program p).machine bits := by
  rw [initList_bool,initList_bool]
  change (⟨some (Sum.inl p.main),(p.initial,none),
    embedStacks (baseStack p) (Function.update (fun _ => []) p.input bits)⟩ : (program p).machine.Cfg) = _
  rw [embedStacks_pure]
  rfl

lemma first_handoff (bits : List Bool) :
    baseCfg p (haltList p.machine bits) = firstCfg p (initList reverseProgram.machine bits) := by
  rw [haltList_bool,initList_bool]
  change (⟨some (Sum.inr false),(p.initial,none),
    embedStacks (baseStack p) (Function.update (fun _ => []) p.output bits)⟩ : (program p).machine.Cfg) =
    ⟨some (Sum.inr false),(p.initial,none),
    embedStacks (firstStack p) (Function.update (fun _ => []) false bits)⟩
  rw [embedStacks_pure,embedStacks_pure]
  rfl

lemma second_handoff (bits : List Bool) :
    firstCfg p (haltList reverseProgram.machine bits) = secondCfg p (initList reverseProgram.machine bits) := by
  rw [haltList_bool,initList_bool]
  change (⟨some (Sum.inr true),(p.initial,none),
    embedStacks (firstStack p) (Function.update (fun _ => []) true bits)⟩ : (program p).machine.Cfg) =
    ⟨some (Sum.inr true),(p.initial,none),
    embedStacks (secondStack p) (Function.update (fun _ => []) false bits)⟩
  rw [embedStacks_pure,embedStacks_pure]
  rfl

lemma second_final (bits : List Bool) :
    secondCfg p (haltList reverseProgram.machine bits) = haltList (program p).machine bits := by
  rw [haltList_bool,haltList_bool]
  change (⟨none,(p.initial,none),
    embedStacks (secondStack p) (Function.update (fun _ => []) true bits)⟩ : (program p).machine.Cfg) = _
  rw [embedStacks_pure]
  rfl

noncomputable def outputs {x y : List Bool} {m : ℕ}
    (h : TM2OutputsInTime p.machine x (some y) m) :
    TM2OutputsInTime (program p).machine x (some y) (m+2*(y.length+1)) := by
  have h1 := reverse_computes.outputs y
  have h2 := reverse_computes.outputs y.reverse
  have h0' := iterate_transfer p.machine.step (program p).machine.step (baseCfg p) (base_step p)
    h.steps (initList p.machine x) (haltList p.machine y) h.evals_in_steps
  have h1' := iterate_transfer reverseProgram.machine.step (program p).machine.step (firstCfg p) (first_step p)
    h1.steps (initList reverseProgram.machine y) (haltList reverseProgram.machine y.reverse) h1.evals_in_steps
  have h2' := iterate_transfer reverseProgram.machine.step (program p).machine.step (secondCfg p) (second_step p)
    h2.steps (initList reverseProgram.machine y.reverse) (haltList reverseProgram.machine y.reverse.reverse) h2.evals_in_steps
  rw [base_initial,first_handoff] at h0'
  rw [second_handoff] at h1'
  rw [second_final] at h2'
  simp only [List.reverse_reverse] at h2'
  refine ⟨⟨h2.steps+(h1.steps+h.steps),?_⟩,?_⟩
  · change (fun s : Option (program p).machine.Cfg => s.bind (program p).machine.step)^[h2.steps+(h1.steps+h.steps)]
      (some (initList (program p).machine x)) = some (haltList (program p).machine y)
    rw [Function.iterate_add_apply,Function.iterate_add_apply,h0',h1',h2']
  · change h2.steps+(h1.steps+h.steps) ≤ m+2*(y.length+1)
    have hm0 := h.steps_le_m
    have hm1 := h1.steps_le_m
    have hm2 := h2.steps_le_m
    simp only [reverse_computes,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,List.length_reverse] at hm1 hm2
    omega

end SameIO

noncomputable def PolyComputes.sameIO {f : List Bool → List Bool} (h : PolyComputes f) : PolyComputes f where
  program := SameIO.program h.program
  time := h.time+2*(Polynomial.X+h.time*Polynomial.C h.program.maxPush+1)
  outputs x := by
    have hh := SameIO.outputs h.program (h.outputs x)
    refine ⟨hh.toEvalsTo,?_⟩
    apply hh.steps_le_m.trans
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_ofNat,
      Polynomial.eval_one]
    have hl := h.program.output_length (h.outputs x)
    omega

end MetricKMedianRecovery.BitMachine

end OAI
