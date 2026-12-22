import Polylog.TapeBinary

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Source selection from
the previous Astra upper bound. Combined files and narrowed imports
for Lean 4.37 and Mathlib's TM2ComputableInPolyTime. -/

-- Source Recovery/Mul.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2 StateTransition

namespace BinaryArithmetic

lemma add_length (c : Bool) (xs ys : List Bool) :
    (add c xs ys).length≤xs.length+ys.length+1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [add]
    | cons y ys ih => simp only [add,List.length_cons,List.length_nil] at ⊢; have hh:=ih (carryBit c false y); simp only [List.length_nil] at hh; omega
  | cons x xs ih =>
    cases ys with
    | nil => simp only [add,List.length_cons,List.length_nil] at ⊢; have hh:=ih (carryBit c x false) []; simp only [List.length_nil] at hh; omega
    | cons y ys => simp only [add,List.length_cons]; have hh:=ih (carryBit c x y) ys; omega

def mulFrom : List Bool → List Bool → List Bool → List Bool
  | [],_,acc => acc
  | b::bs,ys,acc => mulFrom bs ys (if b then add false ys (false::acc) else false::acc)

lemma value_mulFrom (xs ys acc : List Bool) :
    value (mulFrom xs ys acc)=2^xs.length*value acc+value xs.reverse*value ys := by
  induction xs generalizing acc with
  | nil => simp [mulFrom,value]
  | cons b xs ih =>
    simp only [mulFrom,ih,List.length_cons,pow_succ,List.reverse_cons,value_append,List.length_reverse]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,value_add,value,Bool.toNat_false,
      Bool.toNat_true,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    all_goals ring

lemma normalize_mulFrom (xs ys : List Bool) :
    normalize (mulFrom xs.reverse ys [])=(value xs*value ys).bits := by
  rw [normalize_eq_bits,value_mulFrom,List.reverse_reverse,value,Nat.mul_zero,Nat.zero_add]

namespace Multiplication

def mStacks (a b c d e : List Bool) : Stacks (Fin 5) := ![a,b,c,d,e]
@[simp] lemma mStacks_0 (a b c d e : List Bool) : mStacks a b c d e 0=a := rfl
@[simp] lemma mStacks_1 (a b c d e : List Bool) : mStacks a b c d e 1=b := rfl
@[simp] lemma mStacks_2 (a b c d e : List Bool) : mStacks a b c d e 2=c := rfl
@[simp] lemma mStacks_3 (a b c d e : List Bool) : mStacks a b c d e 3=d := rfl
@[simp] lemma mStacks_4 (a b c d e : List Bool) : mStacks a b c d e 4=e := rfl

lemma upd0 (a b c d e t : List Bool) :
    Function.update (mStacks a b c d e) 0 t=mStacks t b c d e := by
  funext i; fin_cases i <;> simp [mStacks]
lemma upd1 (a b c d e t : List Bool) :
    Function.update (mStacks a b c d e) 1 t=mStacks a t c d e := by
  funext i; fin_cases i <;> simp [mStacks]
lemma upd2 (a b c d e t : List Bool) :
    Function.update (mStacks a b c d e) 2 t=mStacks a b t d e := by
  funext i; fin_cases i <;> simp [mStacks]
lemma upd3 (a b c d e t : List Bool) :
    Function.update (mStacks a b c d e) 3 t=mStacks a b c t e := by
  funext i; fin_cases i <;> simp [mStacks]
lemma upd4 (a b c d e t : List Bool) :
    Function.update (mStacks a b c d e) 4 t=mStacks a b c d t := by
  funext i; fin_cases i <;> simp [mStacks]

abbrev program : Program where
  K := Fin 5
  input := 0
  output := 3
  Label := Fin 6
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
          (.push 3 (fun _ => false)
            (.branch (fun s => s.2.1.getD false)
              (.load (fun _ => (false,none,none)) (.goto (fun _ => 2)))
              (.load (fun _ => (false,none,none)) (.goto (fun _ => 1)))))
          (.load (fun _ => (false,none,none)) (.goto (fun _ => 5))))
    else if l=2 then
      .pop 0 (fun s b => (s.1,b,none))
        (.pop 3 (fun s b => (s.1,s.2.1,b))
          (.branch (fun s => s.2.1.isSome || s.2.2.isSome)
            (.branch (fun s => s.2.1.isSome)
              (.push 2 (fun s => s.2.1.getD false)
                (.push 4 (fun s => sumBit s.1 (s.2.1.getD false) (s.2.2.getD false))
                  (.load (fun s => (carryBit s.1 (s.2.1.getD false) (s.2.2.getD false),none,none))
                    (.goto (fun _ => 2)))))
              (.push 4 (fun s => sumBit s.1 false (s.2.2.getD false))
                (.load (fun s => (carryBit s.1 false (s.2.2.getD false),none,none))
                  (.goto (fun _ => 2)))))
            (.branch Prod.fst
              (.push 4 (fun _ => true)
                (.load (fun _ => (false,none,none)) (.goto (fun _ => 3))))
              (.load (fun _ => (false,none,none)) (.goto (fun _ => 3))))))
    else if l=3 then
      .pop 2 (fun s b => (s.1,b,none))
        (.branch (fun s => s.2.1.isSome)
          (.push 0 (fun s => s.2.1.getD false)
            (.load (fun _ => (false,none,none)) (.goto (fun _ => 3))))
          (.load (fun _ => (false,none,none)) (.goto (fun _ => 4))))
    else if l=4 then
      .pop 4 (fun s b => (s.1,b,none))
        (.branch (fun s => s.2.1.isSome)
          (.push 3 (fun s => s.2.1.getD false)
            (.load (fun _ => (false,none,none)) (.goto (fun _ => 4))))
          (.load (fun _ => (false,none,none)) (.goto (fun _ => 1))))
    else
      .pop 0 (fun s b => (s.1,b,none))
        (.branch (fun s => s.2.1.isSome)
          (.load (fun _ => (false,none,none)) (.goto (fun _ => 5)))
          (.load (fun _ => (false,none,none)) .halt))

def cfg (l : Fin 6) (c : Bool) (a b d e f : List Bool) : program.machine.Cfg :=
  ⟨some l,(c,none,none),mStacks a b d e f⟩
def done (ys : List Bool) : program.machine.Cfg :=
  ⟨none,(false,none,none),mStacks [] [] [] ys []⟩

lemma initial (xs : List Bool) : initList program.machine xs=cfg 0 false xs [] [] [] [] := by
  rw [initList_bool]; congr 1
  funext i; fin_cases i <;> simp [program,mStacks]
lemma final (xs : List Bool) : haltList program.machine xs=done xs := by
  rw [haltList_bool]; congr 1
  funext i; fin_cases i <;> simp [program,mStacks]

lemma parse_nil (bs : List Bool) :
    program.machine.step (cfg 0 false [] bs [] [] [])=some (cfg 1 false [] bs [] [] []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0]; rfl
lemma parse_one (bs : List Bool) :
    program.machine.step (cfg 0 false [true] bs [] [] [])=some (cfg 1 false [] bs [] [] []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0]; rfl
lemma parse_false (as bs : List Bool) :
    program.machine.step (cfg 0 false (false::as) bs [] [] [])=some (cfg 1 false as bs [] [] []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0]; rfl
lemma parse_true (b : Bool) (as bs : List Bool) :
    program.machine.step (cfg 0 false (true::b::as) bs [] [] [])=some (cfg 0 false as (b::bs) [] [] []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0,upd1]; rfl

lemma process_nil (ys acc : List Bool) :
    program.machine.step (cfg 1 false ys [] [] acc [])=some (cfg 5 false ys [] [] acc []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd1]; rfl
lemma process_false (xs ys acc : List Bool) :
    program.machine.step (cfg 1 false ys (false::xs) [] acc [])=some (cfg 1 false ys xs [] (false::acc) []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd1,upd3]; rfl
lemma process_true (xs ys acc : List Bool) :
    program.machine.step (cfg 1 false ys (true::xs) [] acc [])=some (cfg 2 false ys xs [] (false::acc) []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd1,upd3]; rfl

lemma sum_nil (c : Bool) (bs ds fs : List Bool) :
    program.machine.step (cfg 2 c [] bs ds [] fs)=
      some (cfg 3 false [] bs ds [] ((if c then [true] else [])++fs)) := by
  cases c <;> simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0,upd3,upd4]
  all_goals rfl
lemma sum_left (c x : Bool) (as bs ds fs : List Bool) :
    program.machine.step (cfg 2 c (x::as) bs ds [] fs)=
      some (cfg 2 (carryBit c x false) as bs (x::ds) [] (sumBit c x false::fs)) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0,upd3,upd2,upd4]; rfl
lemma sum_right (c y : Bool) (bs ds es fs : List Bool) :
    program.machine.step (cfg 2 c [] bs ds (y::es) fs)=
      some (cfg 2 (carryBit c false y) [] bs ds es (sumBit c false y::fs)) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0,upd3,upd4]; rfl
lemma sum_both (c x y : Bool) (as bs ds es fs : List Bool) :
    program.machine.step (cfg 2 c (x::as) bs ds (y::es) fs)=
      some (cfg 2 (carryBit c x y) as bs (x::ds) es (sumBit c x y::fs)) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0,upd3,upd2,upd4]; rfl

lemma resty_nil (a b e : List Bool) :
    program.machine.step (cfg 3 false a b [] [] e)=some (cfg 4 false a b [] [] e) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd2]; rfl
lemma resty_cons (t : Bool) (a b c e : List Bool) :
    program.machine.step (cfg 3 false a b (t::c) [] e)=some (cfg 3 false (t::a) b c [] e) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd2,upd0]; rfl
lemma resta_nil (a b d : List Bool) :
    program.machine.step (cfg 4 false a b [] d [])=some (cfg 1 false a b [] d []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd4]; rfl
lemma resta_cons (t : Bool) (a b d e : List Bool) :
    program.machine.step (cfg 4 false a b [] d (t::e))=some (cfg 4 false a b [] (t::d) e) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd4,upd3]; rfl
lemma clear_nil (acc : List Bool) :
    program.machine.step (cfg 5 false [] [] [] acc [])=some (done acc) := by
  simp [FinTM2.step,cfg,done,program,TM2.step,TM2.stepAux,upd0]; rfl
lemma clear_cons (t : Bool) (ys acc : List Bool) :
    program.machine.step (cfg 5 false (t::ys) [] [] acc [])=some (cfg 5 false ys [] [] acc []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0]; rfl

noncomputable def sum_outputs (c : Bool) (as bs ds es fs : List Bool) :
    EvalsToInTime program.machine.step (cfg 2 c as bs ds es fs)
      (some (cfg 3 false [] bs (as.reverse++ds) [] ((add c as es).reverse++fs)))
      (as.length+es.length+1) := by
  induction as generalizing c es ds fs with
  | nil =>
    induction es generalizing c fs with
    | nil =>
      cases c with
      | false => simpa [add] using one_step (sum_nil false bs ds fs)
      | true => simpa [add] using one_step (sum_nil true bs ds fs)
    | cons y es ih =>
      have hh := step_then (sum_right c y bs ds es fs) (ih (carryBit c false y) (sumBit c false y::fs))
      simpa only [add,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,List.length_nil,Nat.zero_add]
        using hh
  | cons x as ih =>
    cases es with
    | nil =>
      have hh := step_then (sum_left c x as bs ds fs) (ih (carryBit c x false) (x::ds) [] (sumBit c x false::fs))
      simpa only [add,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,List.length_nil,Nat.add_zero]
        using hh
    | cons y es =>
      have hh := step_then (sum_both c x y as bs ds es fs)
        (ih (carryBit c x y) (x::ds) es (sumBit c x y::fs))
      simp only [add,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp; omega)

noncomputable def resta_outputs (a b d e : List Bool) :
    EvalsToInTime program.machine.step (cfg 4 false a b [] d e)
      (some (cfg 1 false a b [] (e.reverse++d) [])) (e.length+1) := by
  induction e generalizing d with
  | nil => exact one_step (resta_nil a b d)
  | cons t e ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using
      step_then (resta_cons t a b d e) (ih (t::d))

noncomputable def resty_outputs (a b c e : List Bool) :
    EvalsToInTime program.machine.step (cfg 3 false a b c [] e)
      (some (cfg 1 false (c.reverse++a) b [] e.reverse [])) (c.length+e.length+2) := by
  induction c generalizing a with
  | nil =>
    simpa only [List.reverse_nil,List.nil_append,List.length_nil,List.append_nil,Nat.zero_add,Nat.add_assoc] using
      step_then (resty_nil a b e) (resta_outputs a b [] e)
  | cons t c ih =>
    have hh := step_then (resty_cons t a b c e) (ih (t::a))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_right_comm] using hh

noncomputable def add_cycle (xs ys acc : List Bool) :
    EvalsToInTime program.machine.step (cfg 2 false ys xs [] acc [])
      (some (cfg 1 false ys xs [] (add false ys acc) []))
      (2*ys.length+acc.length+(add false ys acc).length+3) := by
  have h1 := sum_outputs false ys xs [] acc []
  have h2 := resty_outputs [] xs ys.reverse (add false ys acc).reverse
  simp only [List.append_nil] at h1
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h2
  have hh := MetricKMedianRecovery.BitMachine.eval_trans h1 h2
  exact time_mono hh (by omega)

noncomputable def clear_outputs (ys acc : List Bool) :
    EvalsToInTime program.machine.step (cfg 5 false ys [] [] acc []) (some (done acc)) (ys.length+1) := by
  induction ys with
  | nil => exact one_step (clear_nil acc)
  | cons t ys ih => exact step_then (clear_cons t ys acc) ih

end Multiplication
end BinaryArithmetic
end MetricKMedianRecovery.BitMachine

end OAI

-- Source Recovery/ProcessOutputs.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine

section
open Turing Turing.TM2 StateTransition
namespace BinaryArithmetic.Multiplication

noncomputable def process_outputs (xs ys acc : List Bool) (B : ℕ)
    (hB : acc.length+xs.length*(ys.length+2)≤B) :
    EvalsToInTime program.machine.step (cfg 1 false ys xs [] acc [])
      (some (done (mulFrom xs ys acc))) (10*(xs.length+1)*(B+ys.length+2)) := by
  induction xs generalizing acc with
  | nil =>
    have hh := step_then (process_nil ys acc) (clear_outputs ys acc)
    exact time_mono hh (by simp only [List.length_nil]; omega)
  | cons b xs ih =>
    have hacc : acc.length≤B := by omega
    cases b with
    | false =>
      have hB' : (false::acc).length+xs.length*(ys.length+2)≤B := by
        simp only [List.length_cons,Nat.add_mul] at hB ⊢
        omega
      have hh := step_then (process_false xs ys acc) (ih (false::acc) hB')
      change EvalsToInTime program.machine.step _ (some (done (mulFrom xs ys (false::acc)))) _
      exact time_mono hh (by simp only [List.length_cons]; nlinarith)
    | true =>
      have hl := add_length false ys (false::acc)
      have hB' : (add false ys (false::acc)).length+xs.length*(ys.length+2)≤B := by
        simp only [List.length_cons,Nat.add_mul] at hB hl ⊢
        omega
      have hh := eval_trans (add_cycle xs ys (false::acc)) (ih _ hB')
      have hh' := step_then (process_true xs ys acc) hh
      change EvalsToInTime program.machine.step _
        (some (done (mulFrom xs ys (add false ys (false::acc))))) _
      exact time_mono hh' (by simp only [List.length_cons] at hl ⊢; nlinarith)

noncomputable def parse_phase (xs bs : List Bool) :
    EvalsToInTime program.machine.step (cfg 0 false xs bs [] [] [])
      (some (cfg 1 false (discardPrefix xs) ((extractPrefix xs).reverse++bs) [] [] [])) (xs.length+1) := by
  induction xs using List.twoStepInduction generalizing bs with
  | nil => exact one_step (parse_nil bs)
  | singleton b =>
    cases b with
    | false => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.length_cons,List.length_nil] using
        time_mono (one_step (parse_false [] bs)) (by decide : 1≤2)
    | true => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append,List.length_cons,List.length_nil] using
        time_mono (one_step (parse_one bs)) (by decide : 1≤2)
  | cons_cons b c xs ih _ =>
    cases b with
    | false => simpa only [extractPrefix,discardPrefix,List.reverse_nil,List.nil_append] using
        time_mono (one_step (parse_false (c::xs) bs)) (by simp : 1≤(false::c::xs).length+1)
    | true =>
      have hh := step_then (parse_true c xs bs) (ih (c::bs))
      simp only [extractPrefix,discardPrefix,List.reverse_cons,List.append_assoc,List.singleton_append] at ⊢
      exact time_mono hh (by simp)

lemma projections_length (xs : List Bool) :
    (extractPrefix xs).length≤xs.length ∧ (discardPrefix xs).length≤xs.length := by
  induction xs using List.twoStepInduction with
  | nil => simp [extractPrefix,discardPrefix]
  | singleton b => cases b <;> simp [extractPrefix,discardPrefix]
  | cons_cons b c xs ih _ => cases b <;> simp only [extractPrefix,discardPrefix,List.length_cons,List.length_nil] <;> omega

noncomputable def raw_computes : PolyComputes (fun xs =>
    mulFrom (extractPrefix xs).reverse (discardPrefix xs) []) where
  program := program
  time := 30*(Polynomial.X+1)^3
  outputs xs := by
    let n := xs.length
    let x := (extractPrefix xs).reverse
    let y := discardPrefix xs
    have hx : x.length≤n := by simpa only [x,List.length_reverse] using (projections_length xs).1
    have hy : y.length≤n := (projections_length xs).2
    have h1 := parse_phase xs []
    simp only [List.append_nil] at h1
    have h2 := process_outputs x y [] (n*(n+2)) (by
      simp only [List.length_nil,Nat.zero_add]
      exact Nat.mul_le_mul hx (Nat.add_le_add_right hy 2))
    have hh := eval_trans h1 h2
    change TM2OutputsInTime program.machine xs
      (some (mulFrom x y [])) _
    simp only [TM2OutputsInTime,Option.map_some,initial,final,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    apply time_mono hh
    have htime : 10*(x.length+1)*(n*(n+2)+y.length+2)≤
        10*(n+1)*(n*(n+2)+n+2) := by gcongr
    change 10*(x.length+1)*(n*(n+2)+y.length+2)+(n+1)≤30*(n+1)^3
    calc
      _ ≤ 10*(n+1)*(n*(n+2)+n+2)+(n+1) := Nat.add_le_add_right htime _
      _ ≤ _ := by nlinarith [Nat.zero_le (n^3)]

end BinaryArithmetic.Multiplication
namespace BinaryArithmetic

noncomputable def normalize_computes : PolyComputes normalize :=
  (reverse_computes.comp trim_computes).comp reverse_computes

noncomputable def multiply_computes : PolyComputes (fun xs =>
    normalize (mulFrom (extractPrefix xs).reverse (discardPrefix xs) [])) :=
  Multiplication.raw_computes.comp normalize_computes

noncomputable def multiplication : Turing.TM2ComputableInPolyTime
    (fun p : ℕ×ℕ => pairBits (p.1.bits,p.2.bits)) Nat.bits (fun p => p.1*p.2) :=
  multiply_computes.reencode _ _ (fun p => by
    simp only [pairBits,extractPrefix_pair,discardPrefix_pair,normalize_mulFrom,value_bits])

end BinaryArithmetic
end
open WordOperations BinaryArithmetic
namespace NatOps

noncomputable def add {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>(value (f x)+value (g x)).bits) := by
  have hh := (hf.pair hg).comp BinaryArithmetic.add_computes
  simpa only [Function.comp_def,pairBits,extractPrefix_pair,discardPrefix_pair,normalize_eq_bits,value_add,Bool.toNat_false,Nat.add_zero] using hh

noncomputable def sub {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>(value (f x)-value (g x)).bits) := by
  have hh := (hf.pair hg).comp BinarySubtraction.subtract_computes
  simpa only [Function.comp_def,pairBits,extractPrefix_pair,discardPrefix_pair,
    normalize_eq_bits,BinarySubtraction.value_subtract] using hh

noncomputable def mul {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>(value (f x)*value (g x)).bits) := by
  have hh := (hf.pair hg).comp multiply_computes
  simpa only [Function.comp_def,pairBits,extractPrefix_pair,discardPrefix_pair,normalize_mulFrom] using hh

noncomputable def div {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>(value (f x)/value (g x)).bits) := by
  have hh := ((hf.pair hg).comp BinaryDivision.divide_computes).comp extractPrefix_computes
  simp only [Function.comp_def,BinaryDivision.divide_pair] at hh
  simpa only [pairBits,extractPrefix_pair] using hh

noncomputable def mod {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>(value (f x)%value (g x)).bits) := BinaryGCD.mod_computes hf hg

noncomputable def gcd {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>(Nat.gcd (value (f x)) (value (g x))).bits) := by
  have hh := (hf.pair hg).comp BinaryGCD.gcdWords_computes
  simpa only [Function.comp_def,BinaryGCD.gcdWords_pair] using hh

noncomputable def le {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>[decide (value (f x)≤value (g x))]) := by
  have hh := (hf.pair hg).comp BinarySubtraction.le_computes
  simpa only [Function.comp_def,pairBits,extractPrefix_pair,discardPrefix_pair] using hh

noncomputable def zero {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x=>[decide (value (f x)=0)]) := by
  have hh := hf.comp BinaryDivision.zeroTest_computes
  exact hh

end NatOps
namespace Signed

def encode (z : ℤ) : List Bool := decide (z<0)::z.natAbs.bits
def sign (x : List Bool) : Bool := x.head?.getD false
def mag (x : List Bool) : ℕ := value x.tail
def decode (x : List Bool) : ℤ := if sign x then -(mag x:ℤ) else (mag x:ℤ)
def pack (s : Bool) (x : List Bool) : List Bool :=
  if value x=0 then [false] else s::normalize x

def signed (s : Bool) (n : ℕ) : ℤ := if s then -(n:ℤ) else (n:ℤ)

lemma pack_bits (s : Bool) (n : ℕ) : pack s n.bits=encode (signed s n) := by
  simp only [pack,value_bits,normalize_eq_bits]
  cases s <;> by_cases hn : n=0 <;> simp [signed,encode,hn]; omega

lemma encode_decode (z : ℤ) : decode (encode z)=z := by
  simp only [decode,sign,encode,List.head?_cons,Option.getD_some,mag,List.tail_cons,value_bits,
    decide_eq_true_eq]
  split_ifs with h
  · exact (Int.eq_neg_natAbs_of_nonpos (le_of_lt h)).symm
  · exact Int.natAbs_of_nonneg (le_of_not_gt h)

lemma encode_mag (z : ℤ) : mag (encode z)=z.natAbs := by
  simp only [mag,encode,List.tail_cons,value_bits]

noncomputable def sign_computes : PolyComputes (fun x=>[sign x]) := head_computes

noncomputable def pack_computes {s : List Bool → Bool} {f : List Bool → List Bool}
    (hs : PolyComputes (fun x=>[s x])) (hf : PolyComputes f) :
    PolyComputes (fun x=>pack (s x) (f x)) := by
  have hp := hs.append (hf.comp normalize_computes)
  have hh := (NatOps.zero hf).cond (const_computes [false]) hp
  simpa only [pack,Function.comp_def,List.singleton_append,decide_eq_true_eq] using hh

noncomputable def cast_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x=>encode (value (f x):ℤ)) := by
  have hh := pack_computes (const_computes [false]) (hf.comp normalize_computes)
  simpa only [Function.comp_def,normalize_eq_bits,pack_bits,signed,Bool.false_eq_true,ite_false] using hh

noncomputable def neg_computes : PolyComputes (fun x=>encode (-decode x)) := by
  have hm := tail_computes.comp normalize_computes
  have ha := pack_computes (const_computes [false]) hm
  have hb := pack_computes (const_computes [true]) hm
  have hh := sign_computes.cond ha hb
  have he : (fun x=>if sign x then pack false (normalize x.tail) else pack true (normalize x.tail)) =
      (fun x=>encode (-decode x)) := by
    funext x
    cases h : sign x <;> simp only [h,Bool.false_eq_true,ite_false,ite_true,normalize_eq_bits,pack_bits,signed,decode,mag,neg_neg]
  rw [← he]
  exact hh

lemma signed_add (s t : Bool) (a b : ℕ) :
    signed s a+signed t b =
    if s=t then signed s (a+b)
    else if a≤b then signed t (b-a) else signed s (a-b) := by
  cases s <;> cases t <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,Bool.true_eq_false] <;>
    (try split_ifs) <;> omega

noncomputable def add_computes : PolyComputes (fun x=>
    encode (decode (extractPrefix x)+decode (discardPrefix x))) := by
  let l := extractPrefix_computes
  let r := discardPrefix_computes
  let sl := l.comp sign_computes
  let sr := r.comp sign_computes
  let al := l.comp tail_computes
  let ar := r.comp tail_computes
  have hs := NatOps.add al ar
  have hab := NatOps.sub al ar
  have hba := NatOps.sub ar al
  have hle := NatOps.le al ar
  have hdiff := hle.cond (pack_computes sr hba) (pack_computes sl hab)
  have hsum := pack_computes sl hs
  have ha := sr.cond hsum hdiff
  have hb := sr.cond hdiff hsum
  have hh := sl.cond ha hb
  have he (x : List Bool) :
      encode (decode (extractPrefix x)+decode (discardPrefix x)) =
      if sign (extractPrefix x) then
        if sign (discardPrefix x) then pack (sign (extractPrefix x)) (mag (extractPrefix x)+mag (discardPrefix x)).bits
        else if mag (extractPrefix x)≤ mag (discardPrefix x) then
          pack (sign (discardPrefix x)) (mag (discardPrefix x)-mag (extractPrefix x)).bits
        else pack (sign (extractPrefix x)) (mag (extractPrefix x)-mag (discardPrefix x)).bits
      else if sign (discardPrefix x) then
        if mag (extractPrefix x)≤ mag (discardPrefix x) then
          pack (sign (discardPrefix x)) (mag (discardPrefix x)-mag (extractPrefix x)).bits
        else pack (sign (extractPrefix x)) (mag (extractPrefix x)-mag (discardPrefix x)).bits
      else pack (sign (extractPrefix x)) (mag (extractPrefix x)+mag (discardPrefix x)).bits := by
    change encode (signed (sign (extractPrefix x)) _ + signed (sign (discardPrefix x)) _)=_
    rw [signed_add]
    cases hl : sign (extractPrefix x) <;> cases hr : sign (discardPrefix x) <;>
      simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,pack_bits] <;>
      split_ifs <;> rfl
  simp_rw [he]
  convert hh using 1
  funext x
  dsimp [mag,Function.comp_def]
  simp only [decide_eq_true_eq]
  rfl

noncomputable def addition : Turing.TM2ComputableInPolyTime
    (fun p : ℤ×ℤ=>pairBits (encode p.1,encode p.2)) encode (fun p=>p.1+p.2) :=
  add_computes.reencode _ _ (fun p=>by
    simp only [pairBits,extractPrefix_pair,discardPrefix_pair,encode_decode])

end Signed
end MetricKMedianRecovery.BitMachine

end OAI

-- Source Recovery/MulComputes.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace Signed

noncomputable def mul_computes : PolyComputes (fun x=>
    encode (decode (extractPrefix x)*decode (discardPrefix x))) := by
  let l := extractPrefix_computes
  let r := discardPrefix_computes
  let sl := l.comp sign_computes
  let sr := r.comp sign_computes
  let al := l.comp tail_computes
  let ar := r.comp tail_computes
  have hm := NatOps.mul al ar
  have hp := pack_computes (const_computes [false]) hm
  have hn := pack_computes (const_computes [true]) hm
  have hh := sl.cond (sr.cond hp hn) (sr.cond hn hp)
  convert hh using 1
  funext x
  dsimp only [Function.comp_def]
  cases hl : sign (extractPrefix x) <;> cases hr : sign (discardPrefix x) <;>
    simp only [decode,hl,hr,Bool.false_eq_true,ite_false,ite_true,pack_bits,signed,mag,
      Int.natCast_mul,neg_mul,mul_neg,neg_neg]

noncomputable def le_computes : PolyComputes (fun x=>
    [decide (decode (extractPrefix x)≤decode (discardPrefix x))]) := by
  let l := extractPrefix_computes
  let r := discardPrefix_computes
  let sl := l.comp sign_computes
  let sr := r.comp sign_computes
  let al := l.comp tail_computes
  let ar := r.comp tail_computes
  have hl := NatOps.le al ar
  have hr := NatOps.le ar al
  have hz := NatOps.zero (NatOps.add al ar)
  have hh := sl.cond (sr.cond hr (const_computes [true])) (sr.cond hz hl)
  convert hh using 1
  funext x
  dsimp only [Function.comp_def]
  cases h1 : sign (extractPrefix x) <;> cases h2 : sign (discardPrefix x) <;>
    simp only [decode,h1,h2,Bool.false_eq_true,ite_false,ite_true,mag,value_bits]
  all_goals congr 1; simp only [decide_eq_decide,decide_eq_true_eq]; omega

noncomputable def add {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>encode (decode (f x)+decode (g x))) := by
  have hh := (hf.pair hg).comp add_computes
  simpa only [Function.comp_def,pairBits,extractPrefix_pair,discardPrefix_pair] using hh

noncomputable def mul {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>encode (decode (f x)*decode (g x))) := by
  have hh := (hf.pair hg).comp mul_computes
  simpa only [Function.comp_def,pairBits,extractPrefix_pair,discardPrefix_pair] using hh

noncomputable def le {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>[decide (decode (f x)≤decode (g x))]) := by
  have hh := (hf.pair hg).comp le_computes
  simpa only [Function.comp_def,pairBits,extractPrefix_pair,discardPrefix_pair] using hh

noncomputable def neg {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x=>encode (-decode (f x))) := hf.comp neg_computes

noncomputable def subtraction : Turing.TM2ComputableInPolyTime
    (fun p : ℤ×ℤ=>pairBits (encode p.1,encode p.2)) encode (fun p=>p.1-p.2) := by
  have hh := add extractPrefix_computes (neg discardPrefix_computes)
  apply hh.reencode
  intro p
  simp only [pairBits,extractPrefix_pair,discardPrefix_pair,encode_decode,sub_eq_add_neg]

noncomputable def multiplication : Turing.TM2ComputableInPolyTime
    (fun p : ℤ×ℤ=>pairBits (encode p.1,encode p.2)) encode (fun p=>p.1*p.2) :=
  mul_computes.reencode _ _ (fun p=>by
    simp only [pairBits,extractPrefix_pair,discardPrefix_pair,encode_decode])

noncomputable def lessEqual : Turing.TM2ComputableInPolyTime
    (fun p : ℤ×ℤ=>pairBits (encode p.1,encode p.2)) (fun b:Bool=>[b]) (fun p=>decide (p.1≤p.2)) :=
  le_computes.reencode _ _ (fun p=>by
    simp only [pairBits,extractPrefix_pair,discardPrefix_pair,encode_decode])

@[simp] lemma natAbs_signed (s : Bool) (n : ℕ) : (signed s n).natAbs=n := by
  cases s <;> simp [signed]
lemma signed_div_nat (s : Bool) (n d : ℕ) (hd : d∣n) :
    signed s (n/d)=signed s n/(d:ℤ) := by
  cases s <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,Int.natCast_ediv]
  rw [Int.neg_ediv_of_dvd (by exact_mod_cast hd)]

end Signed
namespace BinaryRational

def encode (x : ℚ) : List Bool := pairBits (Signed.encode x.num,x.den.bits)
def numerator (x : List Bool) : List Bool := extractPrefix x
def denominator (x : List Bool) : List Bool := discardPrefix x
def decode (x : List Bool) : ℚ := mkRat (Signed.decode (numerator x)) (value (denominator x))

lemma decode_encode (x : ℚ) : decode (encode x)=x := by
  simp only [decode,numerator,denominator,encode,pairBits,extractPrefix_pair,discardPrefix_pair,
    Signed.encode_decode,value_bits,Rat.mkRat_self]

def divisor (x : List Bool) : List Bool :=
  (Nat.gcd (Signed.mag (numerator x)) (value (denominator x))).bits

def reduceNonzero (x : List Bool) : List Bool :=
  pairBits (Signed.pack (Signed.sign (numerator x))
    (Signed.mag (numerator x)/value (divisor x)).bits,
    (value (denominator x)/value (divisor x)).bits)

def reduce (x : List Bool) : List Bool :=
  if value (denominator x)=0 then encode 0 else reduceNonzero x

noncomputable def numerator_computes : PolyComputes numerator := extractPrefix_computes
noncomputable def denominator_computes : PolyComputes denominator := discardPrefix_computes
noncomputable def divisor_computes : PolyComputes divisor := by
  unfold divisor Signed.mag
  exact NatOps.gcd (numerator_computes.comp tail_computes) denominator_computes

noncomputable def reduceNonzero_computes : PolyComputes reduceNonzero := by
  have hn := NatOps.div (numerator_computes.comp tail_computes) divisor_computes
  have hd := NatOps.div denominator_computes divisor_computes
  have hs := numerator_computes.comp Signed.sign_computes
  unfold reduceNonzero Signed.mag
  exact (Signed.pack_computes hs hn).pair hd

noncomputable def reduce_computes : PolyComputes reduce := by
  have hz := NatOps.zero denominator_computes
  have hh := hz.cond (const_computes (encode 0)) reduceNonzero_computes
  unfold reduce
  simpa only [decide_eq_true_eq] using hh

lemma reduce_correct (x : List Bool) : reduce x=encode (decode x) := by
  let s := Signed.sign (numerator x)
  let n := Signed.mag (numerator x)
  let d := value (denominator x)
  have hn : Signed.decode (numerator x)=Signed.signed s n := rfl
  by_cases hd : d=0
  · simp only [reduce,show value (denominator x)=0 from hd,ite_true,decode,Rat.mkRat_zero]
  · have hn' : (mkRat (Signed.signed s n) d).num=Signed.signed s (n/Nat.gcd n d) := by
      rw [Rat.num_mkRat,ite_eq_right hd,Signed.natAbs_signed,Nat.gcd_comm,
        Signed.signed_div_nat s n (Nat.gcd n d) (Nat.gcd_dvd_left n d)]
    have hd' : (mkRat (Signed.signed s n) d).den=d/Nat.gcd n d := by
      rw [Rat.den_mkRat,ite_eq_right hd,Signed.natAbs_signed,Nat.gcd_comm]
    change (if d=0 then _ else _)=_
    rw [ite_eq_right hd]
    simp only [reduceNonzero,divisor,value_bits]
    change pairBits (Signed.pack s (n/(Nat.gcd n d)).bits,(d/(Nat.gcd n d)).bits)=_
    rw [Signed.pack_bits]
    change _=pairBits (Signed.encode (mkRat (Signed.signed s n) d).num,
      (mkRat (Signed.signed s n) d).den.bits)
    rw [hn',hd']

noncomputable def normalize_computes : PolyComputes (fun x=>encode (decode x)) := by
  have he : reduce=(fun x=>encode (decode x)) := funext reduce_correct
  rw [← he]
  exact reduce_computes

noncomputable def normalize : Turing.TM2ComputableInPolyTime
    (fun p : ℤ×ℕ=>pairBits (Signed.encode p.1,p.2.bits)) encode (fun p=>mkRat p.1 p.2) :=
  normalize_computes.reencode _ _ (fun p=>by
    simp only [decode,numerator,denominator,pairBits,extractPrefix_pair,discardPrefix_pair,
      Signed.encode_decode,value_bits])

end BinaryRational
end MetricKMedianRecovery.BitMachine

end OAI
