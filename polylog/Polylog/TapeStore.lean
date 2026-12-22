import Polylog.TapeCompose

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Source selection from
the previous Astra upper bound. Combined files and narrowed imports
for Lean 4.37 and Mathlib's TM2ComputableInPolyTime. -/

-- Source Recovery/Store.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2 StateTransition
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
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0]; rfl
lemma copy_cons (x : Bool) (a b c : List Bool) :
    (program true).machine.step (cfg true 0 (x::a) b c)=some (cfg true 0 a (x::b) (x::c)) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0,upd1,upd2]; rfl
lemma parse_nil (b : List Bool) :
    (program false).machine.step (cfg false 0 [] b [])=some (cfg false 1 [] b []) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0]; rfl
lemma parse_false (a b : List Bool) :
    (program false).machine.step (cfg false 0 (false::a) b [])=some (cfg false 1 a b []) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0]; rfl
lemma parse_one (b : List Bool) :
    (program false).machine.step (cfg false 0 [true] b [])=some (cfg false 1 [] b []) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0]; rfl
lemma parse_true (x : Bool) (a b : List Bool) :
    (program false).machine.step (cfg false 0 (true::x::a) b [])=some (cfg false 0 a (x::b) []) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0,upd1]; rfl
lemma reverse_nil (mode : Bool) (b c : List Bool) :
    (program mode).machine.step (cfg mode 1 [] b c)=some (cfg mode 2 [] b c) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0]; rfl
lemma reverse_cons (mode x : Bool) (a b c : List Bool) :
    (program mode).machine.step (cfg mode 1 (x::a) b c)=some (cfg mode 1 a b (x::c)) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd0,upd2]; rfl
lemma restore_nil (mode : Bool) (a c : List Bool) :
    (program mode).machine.step (cfg mode 2 a [] c)=some (cfg mode 3 (false::a) [] c) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd1,upd0]; rfl
lemma restore_cons (mode x : Bool) (a b c : List Bool) :
    (program mode).machine.step (cfg mode 2 a (x::b) c)=some (cfg mode 2 (x::a) b c) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd1,upd0]; rfl
lemma encode_nil (mode : Bool) (a : List Bool) :
    (program mode).machine.step (cfg mode 3 a [] [])=some (done mode a) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,done,upd2]; rfl
lemma encode_cons (mode x : Bool) (a c : List Bool) :
    (program mode).machine.step (cfg mode 3 a [] (x::c))=some (cfg mode 3 (true::x::a) [] c) := by
  simp [FinTM2.step,program,TM2.step,TM2.stepAux,cfg,upd2,upd0]; rfl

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

-- Source Recovery/Value.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2 StateTransition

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
  | zero => rfl
  | bit b n h ih =>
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
  rfl
lemma parse_one (ys : List Bool) :
    addProgram.machine.step (cfg 0 false [true] ys [])=some (cfg 1 false [] ys []) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero]
  rfl
lemma parse_false (xs ys : List Bool) :
    addProgram.machine.step (cfg 0 false (false::xs) ys [])=some (cfg 1 false xs ys []) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero]
  rfl
lemma parse_true (b : Bool) (xs ys : List Bool) :
    addProgram.machine.step (cfg 0 false (true::b::xs) ys [])=some (cfg 0 false xs (b::ys) []) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero,update_one]
  rfl

lemma rev_nil (xs zs : List Bool) :
    addProgram.machine.step (cfg 1 false xs [] zs)=some (cfg 2 false xs [] zs) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_one]
  rfl
lemma rev_cons (b : Bool) (xs ys zs : List Bool) :
    addProgram.machine.step (cfg 1 false xs (b::ys) zs)=some (cfg 1 false xs ys (b::zs)) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_one,update_two]
  rfl

lemma sum_nil (c : Bool) (zs : List Bool) :
    addProgram.machine.step (cfg 2 c [] zs [])=some (done ((if c then [true] else [])++zs)) := by
  cases c <;> simp [FinTM2.step,cfg,done,addProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]
  all_goals rfl

lemma sum_cons_nil (c x : Bool) (xs zs : List Bool) :
    addProgram.machine.step (cfg 2 c [] zs (x::xs))=
      some (cfg 2 (carryBit c x false) [] (sumBit c x false::zs) xs) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]
  rfl
lemma sum_nil_cons (c y : Bool) (ys zs : List Bool) :
    addProgram.machine.step (cfg 2 c (y::ys) zs [])=
      some (cfg 2 (carryBit c false y) ys (sumBit c false y::zs) []) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]
  rfl
lemma sum_cons_cons (c x y : Bool) (xs ys zs : List Bool) :
    addProgram.machine.step (cfg 2 c (y::ys) zs (x::xs))=
      some (cfg 2 (carryBit c x y) ys (sumBit c x y::zs) xs) := by
  simp [FinTM2.step,cfg,addProgram,TM2.step,TM2.stepAux,update_zero,update_two,update_one]
  rfl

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

-- Source Recovery/Normalize.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2 StateTransition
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
  rfl
lemma trim_false (xs : List Bool) :
    trimProgram.machine.step (trimCfg (false::xs))=some (trimCfg xs) := by
  simp [FinTM2.step,trimCfg,trimProgram,TM2.step,TM2.stepAux,unit_update]
  rfl
lemma trim_true (xs : List Bool) :
    trimProgram.machine.step (trimCfg (true::xs))=some (trimDone (true::xs)) := by
  simp [FinTM2.step,trimCfg,trimDone,trimProgram,TM2.step,TM2.stepAux,unit_update]
  rfl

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

noncomputable def addition : Turing.TM2ComputableInPolyTime
    (fun p : ℕ×ℕ => pairBits (p.1.bits,p.2.bits)) Nat.bits (fun p => p.1+p.2) :=
  add_computes.reencode _ _ (fun p => by
    simp only [pairBits,extractPrefix_pair,discardPrefix_pair,normalize_add])

end BinaryArithmetic
end MetricKMedianRecovery.BitMachine

end OAI

-- Source Recovery/BorrowBit.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2 StateTransition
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
