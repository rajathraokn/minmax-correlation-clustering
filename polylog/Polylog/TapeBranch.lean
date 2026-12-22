import Polylog.TapeStore

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Source selection from
the previous Astra upper bound. Combined files and narrowed imports
for Lean 4.37 and Mathlib's TM2ComputableInPolyTime. -/

-- Source Machines/SubProgram.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2 StateTransition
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
  rfl
lemma parse_one (ys : List Bool) :
    subProgram.machine.step (cfg 0 false [true] ys [])=some (cfg 1 false [] ys []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero]
  rfl
lemma parse_false (xs ys : List Bool) :
    subProgram.machine.step (cfg 0 false (false::xs) ys [])=some (cfg 1 false xs ys []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero]
  rfl
lemma parse_true (b : Bool) (xs ys : List Bool) :
    subProgram.machine.step (cfg 0 false (true::b::xs) ys [])=some (cfg 0 false xs (b::ys) []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero,update_one]
  rfl

lemma rev_nil (xs zs : List Bool) :
    subProgram.machine.step (cfg 1 false xs [] zs)=some (cfg 2 false xs [] zs) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_one]
  rfl
lemma rev_cons (b : Bool) (xs ys zs : List Bool) :
    subProgram.machine.step (cfg 1 false xs (b::ys) zs)=some (cfg 1 false xs ys (b::zs)) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_one,update_two]
  rfl

lemma clear_nil : subProgram.machine.step (cfg 3 false [] [] [])=some (done []) := by
  simp [FinTM2.step,cfg,done,subProgram,TM2.step,TM2.stepAux,update_one]
  rfl
lemma clear_cons (b : Bool) (xs : List Bool) :
    subProgram.machine.step (cfg 3 false [] (b::xs) [])=some (cfg 3 false [] xs []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_one]
  rfl

noncomputable def clear_outputs (xs : List Bool) :
    EvalsToInTime subProgram.machine.step (cfg 3 false [] xs []) (some (done [])) (xs.length+1) := by
  induction xs with
  | nil => exact one_step clear_nil
  | cons b xs ih => simpa only [List.length_cons,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
        (step_then (clear_cons b xs) ih)

lemma sum_nil_false (zs : List Bool) :
    subProgram.machine.step (cfg 2 false [] zs [])=some (done zs) := by
  simp [FinTM2.step,cfg,done,subProgram,TM2.step,TM2.stepAux,update_zero,update_two]
  rfl
lemma sum_nil_true (zs : List Bool) :
    subProgram.machine.step (cfg 2 true [] zs [])=some (cfg 3 false [] zs []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero,update_two]
  rfl
lemma sum_cons_nil (c x : Bool) (xs zs : List Bool) :
    subProgram.machine.step (cfg 2 c [] zs (x::xs))=
      some (cfg 2 (borrowBit c x false) [] (sumBit c x false::zs) xs) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]
  rfl
lemma sum_nil_cons (c y : Bool) (ys zs : List Bool) :
    subProgram.machine.step (cfg 2 c (y::ys) zs [])=
      some (cfg 2 (borrowBit c false y) ys (sumBit c false y::zs) []) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]
  rfl
lemma sum_cons_cons (c x y : Bool) (xs ys zs : List Bool) :
    subProgram.machine.step (cfg 2 c (y::ys) zs (x::xs))=
      some (cfg 2 (borrowBit c x y) ys (sumBit c x y::zs) xs) := by
  simp [FinTM2.step,cfg,subProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]
  rfl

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

noncomputable def subtraction : Turing.TM2ComputableInPolyTime
    (fun p : ℕ×ℕ => pairBits (p.1.bits,p.2.bits)) Nat.bits (fun p => p.1-p.2) :=
  subtract_computes.reencode _ _ (fun p => by
    simp only [pairBits,extractPrefix_pair,discardPrefix_pair,normalize_subtract])

end BinarySubtraction
end MetricKMedianRecovery.BitMachine

end OAI

-- Source Encoding/PushWord.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2 StateTransition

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
  rfl
lemma cons_step (q : Q) (b : Bool) (xs : List Bool) :
    (program q₀ next out).machine.step (cfg q₀ next out q (b::xs))=
      some (cfg q₀ next out (next q b) xs) := by
  simp [FinTM2.step,program,cfg,TM2.step,TM2.stepAux,unit_update]
  rfl
lemma finish_step (q : Q) : (program q₀ next out).machine.step (finish q₀ next out q)=
    some (done q₀ next out (out q)) := by
  simp [FinTM2.step,program,finish,done,TM2.step,pushWord_step,TM2.stepAux,unit_update]
  rfl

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

-- Source Recovery/Store2.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2 StateTransition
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
  simp [FinTM2.step,appendProgram,cfg,TM2.step,TM2.stepAux,upd0]; rfl
lemma parse_one (ys : List Bool) : appendProgram.machine.step (cfg false [true] ys)=some (cfg true [] ys) := by
  simp [FinTM2.step,appendProgram,cfg,TM2.step,TM2.stepAux,upd0]; rfl
lemma parse_false (xs ys : List Bool) : appendProgram.machine.step (cfg false (false::xs) ys)=some (cfg true xs ys) := by
  simp [FinTM2.step,appendProgram,cfg,TM2.step,TM2.stepAux,upd0]; rfl
lemma parse_true (b : Bool) (xs ys : List Bool) :
    appendProgram.machine.step (cfg false (true::b::xs) ys)=some (cfg false xs (b::ys)) := by
  simp [FinTM2.step,appendProgram,cfg,TM2.step,TM2.stepAux,upd0,upd1]; rfl
lemma restore_nil (xs : List Bool) : appendProgram.machine.step (cfg true xs [])=some (done xs) := by
  simp [FinTM2.step,appendProgram,cfg,done,TM2.step,TM2.stepAux,upd1]; rfl
lemma restore_cons (b : Bool) (xs ys : List Bool) :
    appendProgram.machine.step (cfg true xs (b::ys))=some (cfg true (b::xs) ys) := by
  simp [FinTM2.step,appendProgram,cfg,TM2.step,TM2.stepAux,upd0,upd1]; rfl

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
    rfl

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
    all_goals rfl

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
