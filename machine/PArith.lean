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
import PBase

namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2

lemma embedStacks_refl {K : Type} (s : Stacks K) : embedStacks (Function.Embedding.refl K) s = s := by
  funext k
  exact embedStacks_apply (Function.Embedding.refl K) s k

namespace While
variable (p : Program)

noncomputable abbrev program : Program where
  K := p.K
  input := p.input
  output := p.input
  Label := Option p.Label
  main := none
  State := p.State × Option Bool
  initial := (p.initial,none)
  code l := match l with
    | none => .peek p.input (fun _ b => (p.initial,b))
        (.branch (fun s => decide (s.2 = some true))
          (.load (fun _ => (p.initial,none)) (.goto (fun _ => some p.main)))
          (.load (fun _ => (p.initial,none)) .halt))
    | some l => renameStmt (Function.Embedding.refl p.K) some (fun s => (s,none)) Prod.fst
        (some none) (p.code l)

noncomputable def runCfg : p.machine.Cfg → (program p).machine.Cfg :=
  renameCfg (Function.Embedding.refl p.K) some (fun s => (s,none)) (some none)
def controlCfg (x : List Bool) : (program p).machine.Cfg :=
  ⟨some none,(p.initial,none),Function.update (fun _ => []) p.input x⟩

lemma run_step (s t : p.machine.Cfg) (h : p.machine.step s = some t) :
    (program p).machine.step (runCfg p s) = some (runCfg p t) := by
  rcases s with ⟨l,v,stk⟩
  cases l with
  | none => simp only [FinTM2.step,TM2.step] at h; contradiction
  | some l =>
    simp only [FinTM2.step,TM2.step] at h
    have ht := Option.some.inj h
    subst t
    change some (TM2.stepAux (renameStmt (Function.Embedding.refl p.K) some (fun s => (s,none)) Prod.fst
      (some none) (p.code l)) (v,none) (embedStacks (Function.Embedding.refl p.K) stk)) = _
    rw [stepAux_rename _ _ _ _ (fun _ => rfl)]
    rfl

lemma initial (x : List Bool) : initList (program p).machine x = controlCfg p x := by
  rw [initList_bool]
  rfl

lemma start (x : List Bool) (h : x.head? = some true) :
    (program p).machine.step (controlCfg p x) = some (runCfg p (initList p.machine x)) := by
  rw [initList_bool]
  simp only [FinTM2.step,controlCfg,program,TM2.step,TM2.stepAux,Function.update_self,h,
    decide_true,Bool.cond_true,runCfg,renameCfg,Option.elim_some,embedStacks_refl]


lemma stop (x : List Bool) (h : x.head? ≠ some true) :
    (program p).machine.step (controlCfg p x) = some (haltList (program p).machine x) := by
  rw [haltList_bool]
  simp only [FinTM2.step,controlCfg,program,TM2.step,TM2.stepAux,Function.update_self,h,
    decide_false,Bool.cond_false]


lemma handoff (he : p.output = p.input) (x : List Bool) :
    runCfg p (haltList p.machine x) = controlCfg p x := by
  rw [haltList_bool]
  change (⟨some none,(p.initial,none),
    embedStacks (Function.Embedding.refl p.K) (Function.update (fun _ => []) p.output x)⟩ : (program p).machine.Cfg) = _
  rw [embedStacks_refl,he]
  rfl

noncomputable def advance {x y : List Bool} {m : ℕ} (he : p.output = p.input)
    (hstart : x.head? = some true) (h : TM2OutputsInTime p.machine x (some y) m) :
    EvalsToInTime (program p).machine.step (controlCfg p x) (some (controlCfg p y)) (m+1) := by
  have hh := iterate_transfer p.machine.step (program p).machine.step (runCfg p) (run_step p)
    h.steps (initList p.machine x) (haltList p.machine y) h.evals_in_steps
  rw [handoff p he] at hh
  exact step_then (start p x hstart) ⟨⟨h.steps,hh⟩,h.steps_le_m⟩

def next (f : List Bool → List Bool) (x : List Bool) : List Bool :=
  if x.head? = some true then f x else x

lemma next_fixed (f : List Bool → List Bool) (x : List Bool) (h : x.head? ≠ some true) (n : ℕ) :
    (next f)^[n] x = x := Function.iterate_fixed (show next f x = x from if_neg h) n

noncomputable def outputs (he : p.output = p.input) (f : List Bool → List Bool) (P : Polynomial ℕ)
    (hf : ∀ x, TM2OutputsInTime p.machine x (some (f x)) (P.eval x.length))
    (n B : ℕ) (x : List Bool)
    (hB : ∀ j ≤ n, ((next f)^[j] x).length ≤ B)
    (hstop : ((next f)^[n] x).head? ≠ some true) :
    EvalsToInTime (program p).machine.step (controlCfg p x)
      (some (haltList (program p).machine ((next f)^[n] x))) (n*(P.eval B+1)+1) := by
  induction n generalizing x with
  | zero => simpa only [Function.iterate_zero_apply,Nat.zero_mul,Nat.zero_add] using one_step (stop p x hstop)
  | succ n ih =>
    by_cases hx : x.head? = some true
    · have hnext : next f x = f x := if_pos hx
      have hBn : ∀ j ≤ n, ((next f)^[j] (f x)).length ≤ B := by
        intro j hj
        have hh := hB (j+1) (Nat.add_le_add_right hj 1)
        simpa only [Function.iterate_succ_apply,hnext] using hh
      have hstopn : ((next f)^[n] (f x)).head? ≠ some true := by
        simpa only [Function.iterate_succ_apply,hnext] using hstop
      have hi := ih (f x) hBn hstopn
      have ha := advance p he hx (hf x)
      have hh := eval_trans ha hi
      have hlen : x.length ≤ B := hB 0 (Nat.zero_le _)
      have ht : P.eval x.length ≤ P.eval B := polynomial_monotone P hlen
      simp only [Function.iterate_succ_apply,hnext]
      exact time_mono hh (by simp only [Nat.succ_mul]; omega)
    · rw [next_fixed f x hx]
      exact time_mono (one_step (stop p x hx)) (by omega)

end While

noncomputable def PolyComputes.whileLoop {f : List Bool → List Bool} (hf : PolyComputes f)
    (fuel : List Bool → ℕ) (Q R : Polynomial ℕ)
    (hq : ∀ x, fuel x ≤ Q.eval x.length)
    (hr : ∀ x j, j ≤ fuel x → ((While.next f)^[j] x).length ≤ R.eval x.length)
    (hs : ∀ x, ((While.next f)^[fuel x] x).head? ≠ some true) :
    PolyComputes (fun x => (While.next f)^[fuel x] x) where
  program := While.program hf.sameIO.program
  time := Q*(hf.sameIO.time.comp R+1)+1
  outputs x := by
    have hh := While.outputs hf.sameIO.program rfl f hf.sameIO.time hf.sameIO.outputs (fuel x)
      (R.eval x.length) x (hr x) (hs x)
    change TM2OutputsInTime (While.program hf.sameIO.program).machine x
      (some ((While.next f)^[fuel x] x)) _
    unfold TM2OutputsInTime
    rw [While.initial]
    refine ⟨hh.toEvalsTo,?_⟩
    apply hh.steps_le_m.trans
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hq x)) 1

end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing
namespace BinaryDivision
open BinaryArithmetic BinarySubtraction WordOperations

def pack (active : Bool) (digits divisor quotient remainder : List Bool) : List Bool :=
  active :: pairBits (digits, pairBits (divisor, pairBits (quotient,remainder)))
def digits (x : List Bool) := extractPrefix x.tail
def divisor (x : List Bool) := extractPrefix (discardPrefix x.tail)
def quotient (x : List Bool) := extractPrefix (discardPrefix (discardPrefix x.tail))
def remainder (x : List Bool) := discardPrefix (discardPrefix (discardPrefix x.tail))

@[simp] lemma decode_pack (a : Bool) (d y q r : List Bool) :
    digits (pack a d y q r)=d ∧ divisor (pack a d y q r)=y ∧
    quotient (pack a d y q r)=q ∧ remainder (pack a d y q r)=r := by
  simp only [digits,divisor,quotient,remainder,pack,List.tail_cons,pairBits,
    extractPrefix_pair,discardPrefix_pair,and_self]

@[simp] lemma digits_pack (a : Bool) (d y q r : List Bool) : digits (pack a d y q r)=d :=
  (decode_pack a d y q r).1
@[simp] lemma divisor_pack (a : Bool) (d y q r : List Bool) : divisor (pack a d y q r)=y :=
  (decode_pack a d y q r).2.1
@[simp] lemma quotient_pack (a : Bool) (d y q r : List Bool) : quotient (pack a d y q r)=q :=
  (decode_pack a d y q r).2.2.1
@[simp] lemma remainder_pack (a : Bool) (d y q r : List Bool) : remainder (pack a d y q r)=r :=
  (decode_pack a d y q r).2.2.2

lemma length_pack (a : Bool) (d y q r : List Bool) :
    (pack a d y q r).length=2*d.length+2*y.length+2*q.length+r.length+4 := by
  simp only [pack,List.length_cons,pairBits_length]
  omega

noncomputable def digits_computes : PolyComputes digits :=
  tail_computes.comp extractPrefix_computes
noncomputable def divisor_computes : PolyComputes divisor :=
  (tail_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def quotient_computes : PolyComputes quotient :=
  ((tail_computes.comp discardPrefix_computes).comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def remainder_computes : PolyComputes remainder :=
  ((tail_computes.comp discardPrefix_computes).comp discardPrefix_computes).comp discardPrefix_computes

noncomputable def pack_computes {d y q r : List Bool → List Bool}
    (a : Bool) (hd : PolyComputes d) (hy : PolyComputes y)
    (hq : PolyComputes q) (hr : PolyComputes r) :
    PolyComputes (fun x=>pack a (d x) (y x) (q x) (r x)) := by
  exact (const_computes [a]).append (hd.pair (hy.pair (hq.pair hr)))

def doubled (x : List Bool) : List Bool := (digits x).head?.getD false :: remainder x
def nextBit (x : List Bool) : Bool := decide (value (divisor x) ≤ value (doubled x))
def reduced (x : List Bool) : List Bool :=
  if nextBit x then normalize (subtract (doubled x) (divisor x)) else doubled x

def step (x : List Bool) : List Bool :=
  if digits x=[] then pack false [] (divisor x) (quotient x) (remainder x)
  else pack true (digits x).tail (divisor x) (nextBit x::quotient x) (reduced x)

noncomputable def doubled_computes : PolyComputes doubled := by
  exact (digits_computes.comp head_computes).append remainder_computes
noncomputable def nextBit_computes : PolyComputes (fun x=>[nextBit x]) := by
  have hh := (divisor_computes.pair doubled_computes).comp le_computes
  simpa only [Function.comp_def,pairBits,extractPrefix_pair,discardPrefix_pair,nextBit] using hh
noncomputable def reduced_computes : PolyComputes reduced := by
  have hh := (doubled_computes.pair divisor_computes).comp subtract_computes
  simp only [Function.comp_def,pairBits,extractPrefix_pair,discardPrefix_pair] at hh
  exact nextBit_computes.cond hh doubled_computes
noncomputable def step_computes : PolyComputes step := by
  have ht := pack_computes true (digits_computes.comp tail_computes) divisor_computes
    (nextBit_computes.append quotient_computes) reduced_computes
  have hf := pack_computes false (const_computes []) divisor_computes quotient_computes remainder_computes
  have hh := (digits_computes.comp isEmpty_computes).cond hf ht
  change PolyComputes (fun xs=>if digits xs=[] then _ else _)
  simpa only [Function.comp_def,decide_eq_true_eq,List.singleton_append] using hh

lemma normalize_length (x : List Bool) : (normalize x).length ≤ x.length := by
  simpa only [BinaryArithmetic.normalize,List.length_reverse] using (List.dropWhile_sublist (l:=x.reverse) (fun b:Bool=>!b)).length_le
lemma subtract_length (x y : List Bool) : (subtract x y).length ≤ max x.length y.length := by
  dsimp only [subtract]
  split_ifs
  · simp
  · exact (difference_length false x y).le
lemma reduced_length (x : List Bool) :
    (reduced x).length ≤ (remainder x).length+(divisor x).length+1 := by
  have hn := normalize_length (subtract (doubled x) (divisor x))
  have hs := subtract_length (doubled x) (divisor x)
  have hd : (doubled x).length=(remainder x).length+1 := rfl
  rw [hd] at hs
  unfold reduced
  split_ifs
  · omega
  · simp only [doubled,List.length_cons]; omega

def mass (x : List Bool) : ℕ :=
  (digits x).length+(divisor x).length+(quotient x).length+(remainder x).length

def next := While.next step

def rank (x : List Bool) : ℕ := if x.head?=some true then (digits x).length+1 else 0

lemma divisor_next (x : List Bool) : divisor (next x)=divisor x := by
  unfold next While.next
  split_ifs
  · unfold step
    split_ifs <;> simp only [divisor_pack]
  · rfl

lemma mass_next (x : List Bool) : mass (next x) ≤ mass x+(divisor x).length+2 := by
  unfold next While.next
  split_ifs
  · unfold step
    split_ifs with h
    · simp only [mass,digits_pack,divisor_pack,quotient_pack,remainder_pack,List.length_nil]
      omega
    · have hr := reduced_length x
      simp only [mass,digits_pack,divisor_pack,quotient_pack,remainder_pack,List.length_cons,
        List.length_tail]
      omega
  · omega

lemma length_next (x : List Bool) :
    (next x).length ≤ max x.length (2*mass (next x)+4) := by
  unfold next While.next
  split_ifs
  · unfold step
    split_ifs <;> simp only [length_pack,mass,digits_pack,divisor_pack,quotient_pack,
      remainder_pack,List.length_nil,List.length_cons,List.length_tail] <;> omega
  · exact Nat.le_max_left _ _

lemma rank_next (x : List Bool) : rank (next x) ≤ rank x-1 := by
  unfold next While.next
  split_ifs with hx
  · unfold step
    split_ifs with hd
    · simp only [rank,pack,List.head?_cons,Option.some.injEq,Bool.false_eq_true,ite_false]
      exact Nat.zero_le _
    · have hh : (pack true (digits x).tail (divisor x) (nextBit x::quotient x) (reduced x)).head?=some true := rfl
      simp only [rank,hh,ite_true,digits_pack,hx,List.length_tail]
      have hp : 0<(digits x).length := List.length_pos_iff.mpr hd
      omega
  · simp only [rank,hx,ite_false,Nat.zero_sub,Nat.le_refl]

lemma projection_bounds (x : List Bool) :
    (digits x).length ≤ x.length ∧ (divisor x).length ≤ x.length ∧
    (quotient x).length ≤ x.length ∧ (remainder x).length ≤ x.length := by
  have h0 : x.tail.length ≤ x.length := by simp only [List.length_tail]; omega
  have h1 := ProductBits.projections_length x.tail
  have h2 := ProductBits.projections_length (discardPrefix x.tail)
  have h3 := ProductBits.projections_length (discardPrefix (discardPrefix x.tail))
  dsimp only [digits,divisor,quotient,remainder]
  omega

lemma rank_bound (x : List Bool) : rank x ≤ x.length+1 := by
  have h := (projection_bounds x).1
  unfold rank
  split_ifs <;> omega

lemma iterate_bounds (x : List Bool) (j : ℕ) :
    divisor (next^[j] x)=divisor x ∧
    mass (next^[j] x) ≤ mass x+j*((divisor x).length+2) ∧
    (next^[j] x).length ≤ x.length+2*mass x+2*j*((divisor x).length+2)+4 ∧
    rank (next^[j] x) ≤ rank x-j := by
  induction j with
  | zero => simp only [Function.iterate_zero_apply,Nat.zero_mul,Nat.add_zero,Nat.sub_zero,
      Nat.le_refl,true_and,and_true]; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hd := divisor_next (next^[j] x)
    have hm := mass_next (next^[j] x)
    have hl := length_next (next^[j] x)
    have hr := rank_next (next^[j] x)
    rw [ih.1] at hd hm
    refine ⟨hd,?_,?_,?_⟩
    · nlinarith [ih.2.1]
    · apply hl.trans
      apply max_le
      · nlinarith [ih.2.2.1]
      · nlinarith [ih.2.1]
    · omega

lemma stop (x : List Bool) : (next^[rank x] x).head?≠some true := by
  have hh := (iterate_bounds x (rank x)).2.2.2
  simp only [Nat.sub_self,Nat.le_zero] at hh
  intro hp
  change (if (next^[rank x] x).head?=some true then (digits (next^[rank x] x)).length+1 else 0)=0 at hh
  rw [if_pos hp] at hh
  omega

noncomputable def loop_computes : PolyComputes (fun x=>next^[rank x] x) := by
  apply step_computes.whileLoop rank (Polynomial.X+1) (20*(Polynomial.X+1)^2)
  · intro x
    simpa only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] using rank_bound x
  · intro x j hj
    have hh := (iterate_bounds x j).2.2.1
    have hq := rank_bound x
    obtain ⟨hd,hy,hb,hr⟩ := projection_bounds x
    simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    change (next^[j] x).length ≤ _
    simp only [mass] at hh
    have hm : j*((divisor x).length+2) ≤ (x.length+1)*(x.length+2) :=
      Nat.mul_le_mul (hj.trans hq) (by omega)
    nlinarith
  · exact stop

end BinaryDivision
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing
namespace BinaryDivision
open BinaryArithmetic BinarySubtraction WordOperations

def digitBit (b : Bool) (y r : List Bool) : Bool := decide (value y ≤ value (b::r))
def digitRem (b : Bool) (y r : List Bool) : List Bool :=
  if digitBit b y r then BinaryArithmetic.normalize (subtract (b::r) y) else b::r

def process : List Bool → List Bool → List Bool → List Bool → List Bool × List Bool
  | [],_,q,r => (q,r)
  | b::ds,y,q,r => process ds y (digitBit b y r::q) (digitRem b y r)

def evalMSB : List Bool → ℕ → ℕ
  | [],n => n
  | b::bs,n => evalMSB bs (2*n+b.toNat)

lemma evalMSB_eq (ds : List Bool) (a : ℕ) :
    evalMSB ds a=2^ds.length*a+value ds.reverse := by
  induction ds generalizing a with
  | nil => simp [evalMSB,value]
  | cons b ds ih =>
    simp only [evalMSB,ih,List.length_cons,pow_succ,List.reverse_cons,value_append,
      List.length_reverse,value,Nat.mul_zero,Nat.add_zero]
    ring

lemma digit_balance (b : Bool) (y q r : List Bool) (hr : value r < value y) :
    value (digitBit b y r::q)*value y+value (digitRem b y r)=
      2*(value q*value y+value r)+b.toNat ∧
    value (digitRem b y r)<value y := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have htwo : value (b::r)<2*value y := by simp only [value]; omega
  by_cases h : value y ≤ value (b::r)
  · have ht : digitBit b y r=true := by simp only [digitBit,h,decide_true]
    have he := Nat.sub_add_cancel h
    simp only [value] at he htwo
    simp only [digitRem,ht,ite_true,normalize_eq_bits,value_bits,
      value_subtract,value,Bool.toNat_true]
    constructor <;> nlinarith
  · have ht : digitBit b y r=false := by simp only [digitBit,h,decide_false]
    have hl : value (b::r)<value y := Nat.lt_of_not_ge h
    simp only [value] at hl
    simp only [digitRem,ht,Bool.false_eq_true,ite_false,value,
      Bool.toNat_false,Nat.zero_add]
    constructor
    · ring
    · exact hl

lemma process_spec (ds y q r : List Bool) (hr : value r<value y) :
    value (process ds y q r).1*value y+value (process ds y q r).2=
      evalMSB ds (value q*value y+value r) ∧
    value (process ds y q r).2<value y := by
  induction ds generalizing q r with
  | nil => exact ⟨rfl,hr⟩
  | cons b ds ih =>
    have hb := digit_balance b y q r hr
    have hh := ih (digitBit b y r::q) (digitRem b y r) hb.2
    simpa only [process,evalMSB,hb.1] using hh

lemma next_pack_nil (y q r : List Bool) :
    next (pack true [] y q r)=pack false [] y q r := by
  change step (pack true [] y q r)=_
  simp only [step,digits_pack,divisor_pack,quotient_pack,remainder_pack,ite_true]

lemma next_pack_cons (b : Bool) (ds y q r : List Bool) :
    next (pack true (b::ds) y q r)=
      pack true ds y (digitBit b y r::q) (digitRem b y r) := by
  change step (pack true (b::ds) y q r)=_
  simp only [step,digits_pack,divisor_pack,quotient_pack,remainder_pack,List.cons_ne_nil,
    ite_false,List.tail_cons,nextBit,doubled,List.head?_cons,Option.getD_some,reduced,
    digitRem,digitBit]


lemma iterate_pack (ds y q r : List Bool) :
    next^[ds.length+1] (pack true ds y q r)=
      pack false [] y (process ds y q r).1 (process ds y q r).2 := by
  induction ds generalizing q r with
  | nil => exact next_pack_nil y q r
  | cons b ds ih =>
    simp only [List.length_cons,Function.iterate_succ_apply,next_pack_cons,process]
    exact ih _ _

lemma rank_pack (ds y q r : List Bool) : rank (pack true ds y q r)=ds.length+1 := by
  have h : (pack true ds y q r).head?=some true := rfl
  simp only [BinaryDivision.rank,h,ite_true,digits_pack]

noncomputable def normalize_computes : PolyComputes BinaryArithmetic.normalize :=
  (reverse_computes.comp trim_computes).comp reverse_computes

noncomputable def zeroTest_computes : PolyComputes (fun x=>[decide (value x=0)]) := by
  have h := normalize_computes.comp isEmpty_computes
  simpa only [Function.comp_def,normalize_eq_bits,bits_eq_nil] using h

def setupWords (x : List Bool) : List Bool :=
  pack true (extractPrefix x).reverse (discardPrefix x) [] []

def withDivision (x : List Bool) : List Bool := next^[rank (setupWords x)] (setupWords x)

def rawDivide (x : List Bool) : List Bool :=
  pairBits (normalize (quotient (withDivision x)),normalize (remainder (withDivision x)))

def divide (x : List Bool) : List Bool :=
  if value (discardPrefix x)=0 then pairBits ([],normalize (extractPrefix x)) else rawDivide x

noncomputable def setupWords_computes : PolyComputes setupWords :=
  pack_computes true (extractPrefix_computes.comp reverse_computes) discardPrefix_computes
    (const_computes []) (const_computes [])

noncomputable def withDivision_computes : PolyComputes withDivision := by
  have hh := setupWords_computes.comp loop_computes
  unfold withDivision
  simpa only [Function.comp_def] using hh

noncomputable def rawDivide_computes : PolyComputes rawDivide := by
  have hq := quotient_computes.comp normalize_computes
  have hr := remainder_computes.comp normalize_computes
  have hh := withDivision_computes.comp (hq.pair hr)
  unfold rawDivide
  simpa only [Function.comp_def] using hh

noncomputable def divide_computes : PolyComputes divide := by
  have hz := discardPrefix_computes.comp zeroTest_computes
  have hf := (const_computes []).pair (extractPrefix_computes.comp normalize_computes)
  have hh := hz.cond hf rawDivide_computes
  change PolyComputes (fun x=>if value (discardPrefix x)=0 then _ else _)
  simpa only [Function.comp_def,decide_eq_true_eq] using hh

lemma divide_pair (x y : List Bool) :
    divide (pairBits (x,y))=pairBits ((value x/value y).bits,(value x%value y).bits) := by
  have ep : extractPrefix (pairBits (x,y))=x := extractPrefix_pair x y
  have er : discardPrefix (pairBits (x,y))=y := discardPrefix_pair x y
  by_cases hy : value y=0
  · simp only [divide,er,ep,hy,ite_true,Nat.div_zero,Nat.zero_bits,Nat.mod_zero,normalize_eq_bits]
  · have hpos : 0<value y := Nat.pos_of_ne_zero hy
    have hs := process_spec x.reverse y [] [] hpos
    simp only [evalMSB_eq,List.reverse_reverse,value,Nat.zero_mul,Nat.mul_zero,Nat.zero_add] at hs
    have hdiv : value x/value y=value (process x.reverse y [] []).1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · nlinarith [hs.2]
    have hmod : value x%value y=value (process x.reverse y [] []).2 := by
      have hd := Nat.mod_add_div (value x) (value y)
      rw [hdiv] at hd
      nlinarith [hs.1]
    simp only [divide,er,hy,ite_false,rawDivide,withDivision,setupWords,ep,rank_pack,
      iterate_pack,quotient_pack,remainder_pack,normalize_eq_bits,hdiv,hmod]

noncomputable def division : TapePoly
    (fun p : ℕ×ℕ=>pairBits (p.1.bits,p.2.bits))
    (fun p : ℕ×ℕ=>pairBits (p.1.bits,p.2.bits)) (fun p=>(p.1/p.2,p.1%p.2)) :=
  divide_computes.reencode _ _ (fun p=>by simpa only [value_bits] using divide_pair p.1.bits p.2.bits)

end BinaryDivision
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing
namespace BinaryGCD
open BinaryArithmetic BinarySubtraction WordOperations

def pack (active : Bool) (a b : List Bool) : List Bool := active::pairBits (a,b)
def first (x : List Bool) : List Bool := extractPrefix x.tail
def second (x : List Bool) : List Bool := discardPrefix x.tail
@[simp] lemma first_pack (c : Bool) (a b : List Bool) : first (pack c a b)=a :=
  extractPrefix_pair a b
@[simp] lemma second_pack (c : Bool) (a b : List Bool) : second (pack c a b)=b :=
  discardPrefix_pair a b
@[simp] lemma length_pack (c : Bool) (a b : List Bool) :
    (pack c a b).length=2*a.length+b.length+2 := by
  simp only [pack,List.length_cons,pairBits_length]
  omega

def firstRem (x : List Bool) : List Bool := (value (first x)%value (second x)).bits
def secondRem (x : List Bool) : List Bool :=
  (value (second x)%(value (first x)%value (second x))).bits

def step (x : List Bool) : List Bool :=
  if value (second x)=0 then pack false (normalize (first x)) []
  else if value (first x)%value (second x)=0 then pack false (normalize (second x)) []
  else pack true (firstRem x) (secondRem x)

noncomputable def first_computes : PolyComputes first := tail_computes.comp extractPrefix_computes
noncomputable def second_computes : PolyComputes second := tail_computes.comp discardPrefix_computes
noncomputable def pack_computes {f g : List Bool → List Bool} (b : Bool)
    (hf : PolyComputes f) (hg : PolyComputes g) : PolyComputes (fun x=>pack b (f x) (g x)) :=
  (const_computes [b]).append (hf.pair hg)

noncomputable def mod_computes {f g : List Bool → List Bool}
    (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>(value (f x)%value (g x)).bits) := by
  have hh := ((hf.pair hg).comp BinaryDivision.divide_computes).comp discardPrefix_computes
  simp only [Function.comp_def,BinaryDivision.divide_pair] at hh
  simpa only [pairBits,discardPrefix_pair] using hh

noncomputable def firstRem_computes : PolyComputes firstRem := mod_computes first_computes second_computes
noncomputable def secondRem_computes : PolyComputes secondRem := by
  have hh := mod_computes second_computes firstRem_computes
  unfold secondRem
  simpa only [firstRem,value_bits] using hh

noncomputable def step_computes : PolyComputes step := by
  have ha := pack_computes false (first_computes.comp BinaryDivision.normalize_computes) (const_computes [])
  have hb := pack_computes false (second_computes.comp BinaryDivision.normalize_computes) (const_computes [])
  have hc := pack_computes true firstRem_computes secondRem_computes
  have hz := firstRem_computes.comp BinaryDivision.zeroTest_computes
  have hc' := hz.cond hb hc
  have hz' := second_computes.comp BinaryDivision.zeroTest_computes
  have hh := hz'.cond ha hc'
  change PolyComputes (fun x=>if value (second x)=0 then _ else if value (first x)%value (second x)=0 then _ else _)
  simpa only [Function.comp_def,firstRem,value_bits,decide_eq_true_eq] using hh

lemma modulus_twice_lt (a b : ℕ) (_ha : 0<a) (hb : 0<b) (hle : b ≤ a) : 2*(a%b)<a := by
  have hm := Nat.mod_lt a hb
  by_cases h : 2*b ≤ a
  · omega
  · have hd : a/b=1 := Nat.div_eq_of_lt_le (by simpa using hle) (by omega)
    have he := Nat.mod_add_div a b
    rw [hd,Nat.mul_one] at he
    omega

lemma size_drop_of_twice_lt (r a : ℕ) (h : 2*r<a) : r.size<a.size := by
  have ha : 0<a.size := Nat.size_pos.mpr (by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  have he := Nat.lt_size_self a
  rw [hk,pow_succ] at he
  have hr : r<2^k := by omega
  have hs := Nat.size_le.mpr hr
  omega

lemma second_mod_size_drop (a b : ℕ) (hb : 0<b) (hr : 0<a%b) :
    (a%b).size+(b%(a%b)).size<a.size+b.size := by
  have h1 := Nat.size_le_size (Nat.mod_le a b)
  have h2 := size_drop_of_twice_lt (b%(a%b)) b
    (modulus_twice_lt b (a%b) hb hr (Nat.le_of_lt (Nat.mod_lt a hb)))
  omega

def measure (x : List Bool) : ℕ := (value (first x)).size+(value (second x)).size
def rank (x : List Bool) : ℕ := if x.head?=some true then measure x+1 else 0
def Good (x : List Bool) : Prop := x.head?=some true ∨ value (second x)=0

def next := While.next step

@[simp] lemma measure_pack (c : Bool) (a b : List Bool) :
    measure (pack c a b)=(value a).size+(value b).size := by
  simp only [measure,first_pack,second_pack]
@[simp] lemma rank_true (a b : List Bool) : rank (pack true a b)=measure (pack true a b)+1 := rfl
@[simp] lemma rank_false (a b : List Bool) : rank (pack false a b)=0 := rfl

lemma step_bounds (x : List Bool) :
    measure (step x) ≤ measure x ∧ rank (step x) ≤ measure x ∧
    (step x).length ≤ 2*measure x+2 := by
  unfold step
  split_ifs with hy hz
  · simp only [measure_pack,normalize_eq_bits,value_bits,value,Nat.size_zero,Nat.add_zero,
      rank_false,length_pack,Nat.size_eq_bits_len,List.length_nil]
    simp only [measure]
    omega
  · simp only [measure_pack,normalize_eq_bits,value_bits,value,Nat.size_zero,Nat.add_zero,
      rank_false,length_pack,Nat.size_eq_bits_len,List.length_nil]
    simp only [measure]
    omega
  · have hh := second_mod_size_drop (value (first x)) (value (second x))
      (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hz)
    simp only [rank_true,length_pack,firstRem,secondRem,measure,first_pack,second_pack,value_bits,Nat.size_eq_bits_len]
    omega

lemma gcd_step (x : List Bool) :
    Nat.gcd (value (first (step x))) (value (second (step x)))=
      Nat.gcd (value (first x)) (value (second x)) := by
  have h1 := Nat.gcd_rec (value (second x)) (value (first x))
  have h2 := Nat.gcd_rec (value (first x)%value (second x)) (value (second x))
  unfold step
  split_ifs with hy hz
  · simp only [first_pack,second_pack,normalize_eq_bits,value_bits,value,hy,Nat.gcd_zero_right]
  · simp only [first_pack,second_pack,normalize_eq_bits,value_bits,value,Nat.gcd_zero_right]
    rw [hz,Nat.gcd_zero_left] at h1
    exact h1.symm.trans (Nat.gcd_comm _ _)
  · simp only [first_pack,second_pack,firstRem,secondRem,value_bits]
    exact (Nat.gcd_comm _ _).trans (h2.symm.trans (h1.symm.trans (Nat.gcd_comm _ _)))

lemma step_good (x : List Bool) : Good (step x) := by
  unfold step
  split_ifs
  · exact Or.inr (by simp only [second_pack,value])
  · exact Or.inr (by simp only [second_pack,value])
  · exact Or.inl rfl

lemma next_bounds (x : List Bool) :
    measure (next x) ≤ measure x ∧ rank (next x) ≤ rank x-1 ∧
    (next x).length ≤ max x.length (2*measure x+2) := by
  unfold next While.next
  split_ifs with hx
  · have hh := step_bounds x
    change measure (step x) ≤ measure x ∧ rank (step x) ≤ (if x.head?=some true then measure x+1 else 0)-1 ∧ _
    rw [if_pos hx]
    exact ⟨hh.1,by simpa using hh.2.1,hh.2.2.trans (Nat.le_max_right _ _)⟩
  · have hr : rank x=0 := if_neg hx
    exact ⟨le_rfl,by simp only [hr,Nat.zero_sub,Nat.le_refl],Nat.le_max_left _ _⟩

lemma gcd_next (x : List Bool) :
    Nat.gcd (value (first (next x))) (value (second (next x)))=
      Nat.gcd (value (first x)) (value (second x)) := by
  unfold next While.next
  split_ifs
  · exact gcd_step x
  · rfl
lemma good_next (x : List Bool) (h : Good x) : Good (next x) := by
  unfold next While.next
  split_ifs
  · exact step_good x
  · exact h

lemma iterate_bounds (x : List Bool) (n : ℕ) :
    measure (next^[n] x) ≤ measure x ∧ rank (next^[n] x) ≤ rank x-n ∧
    (next^[n] x).length ≤ max x.length (2*measure x+2) := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply,Nat.sub_zero,Nat.le_refl,true_and]; exact Nat.le_max_left _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hh := next_bounds (next^[n] x)
    refine ⟨hh.1.trans ih.1,by omega,?_⟩
    apply hh.2.2.trans
    apply max_le ih.2.2
    apply le_trans _ (Nat.le_max_right _ _)
    omega

lemma measure_bound (x : List Bool) : measure x ≤ 2*x.length := by
  have ha := (ProductBits.projections_length x.tail).1
  have hb := (ProductBits.projections_length x.tail).2
  have hsa := Nat.size_le.mpr (BinarySubtraction.value_lt (first x))
  have hsb := Nat.size_le.mpr (BinarySubtraction.value_lt (second x))
  simp only [first,second] at hsa hsb
  simp only [List.length_tail] at ha hb
  simp only [measure,first,second]
  omega

lemma rank_bound (x : List Bool) : rank x ≤ 2*x.length+1 := by
  have hm := measure_bound x
  unfold rank
  split_ifs <;> omega
lemma stop (x : List Bool) : (next^[rank x] x).head?≠some true := by
  have hh := (iterate_bounds x (rank x)).2.1
  simp only [Nat.sub_self,Nat.le_zero] at hh
  intro h
  change (if (next^[rank x] x).head?=some true then measure (next^[rank x] x)+1 else 0)=0 at hh
  rw [if_pos h] at hh
  omega

noncomputable def loop_computes : PolyComputes (fun x=>next^[rank x] x) := by
  apply step_computes.whileLoop rank (2*Polynomial.X+1) (5*Polynomial.X+2)
  · intro x
    simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one] using rank_bound x
  · intro x j _
    have hh := (iterate_bounds x j).2.2
    have hm := measure_bound x
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    change (next^[j] x).length ≤ _
    apply hh.trans
    apply max_le <;> omega
  · exact stop

lemma loop_correct (a b : List Bool) :
    value (first (next^[rank (pack true a b)] (pack true a b)))=Nat.gcd (value a) (value b) := by
  have hh (n : ℕ) : Good (next^[n] (pack true a b)) ∧
      Nat.gcd (value (first (next^[n] (pack true a b))))
        (value (second (next^[n] (pack true a b))))=Nat.gcd (value a) (value b) := by
    induction n with
    | zero => exact ⟨Or.inl rfl,by simp only [Function.iterate_zero_apply,first_pack,second_pack]⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨good_next _ ih.1,(gcd_next _).trans ih.2⟩
  obtain ⟨hg,he⟩ := hh (rank (pack true a b))
  have hz := hg.resolve_left (stop (pack true a b))
  simpa only [hz,Nat.gcd_zero_right] using he

def gcdWords (x : List Bool) : List Bool :=
  normalize (first (next^[rank (pack true (extractPrefix x) (discardPrefix x))]
    (pack true (extractPrefix x) (discardPrefix x))))

noncomputable def gcdWords_computes : PolyComputes gcdWords := by
  have hi := pack_computes true extractPrefix_computes discardPrefix_computes
  have hl := hi.comp loop_computes
  have ht := first_computes.comp BinaryDivision.normalize_computes
  have hh := hl.comp ht
  unfold gcdWords
  simpa only [Function.comp_def] using hh

lemma gcdWords_pair (a b : List Bool) : gcdWords (pairBits (a,b))=(Nat.gcd (value a) (value b)).bits := by
  simp only [gcdWords,pairBits,extractPrefix_pair,discardPrefix_pair,normalize_eq_bits,loop_correct]

noncomputable def gcd : TapePoly
    (fun p : ℕ×ℕ=>pairBits (p.1.bits,p.2.bits)) Nat.bits (fun p=>Nat.gcd p.1 p.2) :=
  gcdWords_computes.reencode _ _ (fun p=>by simpa only [value_bits] using gcdWords_pair p.1.bits p.2.bits)

end BinaryGCD
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2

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
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0]
lemma parse_one (bs : List Bool) :
    program.machine.step (cfg 0 false [true] bs [] [] [])=some (cfg 1 false [] bs [] [] []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0]
lemma parse_false (as bs : List Bool) :
    program.machine.step (cfg 0 false (false::as) bs [] [] [])=some (cfg 1 false as bs [] [] []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0]
lemma parse_true (b : Bool) (as bs : List Bool) :
    program.machine.step (cfg 0 false (true::b::as) bs [] [] [])=some (cfg 0 false as (b::bs) [] [] []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0,upd1]

lemma process_nil (ys acc : List Bool) :
    program.machine.step (cfg 1 false ys [] [] acc [])=some (cfg 5 false ys [] [] acc []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd1]
lemma process_false (xs ys acc : List Bool) :
    program.machine.step (cfg 1 false ys (false::xs) [] acc [])=some (cfg 1 false ys xs [] (false::acc) []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd1,upd3]
lemma process_true (xs ys acc : List Bool) :
    program.machine.step (cfg 1 false ys (true::xs) [] acc [])=some (cfg 2 false ys xs [] (false::acc) []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd1,upd3]

lemma sum_nil (c : Bool) (bs ds fs : List Bool) :
    program.machine.step (cfg 2 c [] bs ds [] fs)=
      some (cfg 3 false [] bs ds [] ((if c then [true] else [])++fs)) := by
  cases c <;> simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0,upd3,upd4]

lemma sum_left (c x : Bool) (as bs ds fs : List Bool) :
    program.machine.step (cfg 2 c (x::as) bs ds [] fs)=
      some (cfg 2 (carryBit c x false) as bs (x::ds) [] (sumBit c x false::fs)) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0,upd3,upd2,upd4]
lemma sum_right (c y : Bool) (bs ds es fs : List Bool) :
    program.machine.step (cfg 2 c [] bs ds (y::es) fs)=
      some (cfg 2 (carryBit c false y) [] bs ds es (sumBit c false y::fs)) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0,upd3,upd4]
lemma sum_both (c x y : Bool) (as bs ds es fs : List Bool) :
    program.machine.step (cfg 2 c (x::as) bs ds (y::es) fs)=
      some (cfg 2 (carryBit c x y) as bs (x::ds) es (sumBit c x y::fs)) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0,upd3,upd2,upd4]

lemma resty_nil (a b e : List Bool) :
    program.machine.step (cfg 3 false a b [] [] e)=some (cfg 4 false a b [] [] e) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd2]
lemma resty_cons (t : Bool) (a b c e : List Bool) :
    program.machine.step (cfg 3 false a b (t::c) [] e)=some (cfg 3 false (t::a) b c [] e) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd2,upd0]
lemma resta_nil (a b d : List Bool) :
    program.machine.step (cfg 4 false a b [] d [])=some (cfg 1 false a b [] d []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd4]
lemma resta_cons (t : Bool) (a b d e : List Bool) :
    program.machine.step (cfg 4 false a b [] d (t::e))=some (cfg 4 false a b [] (t::d) e) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd4,upd3]
lemma clear_nil (acc : List Bool) :
    program.machine.step (cfg 5 false [] [] [] acc [])=some (done acc) := by
  simp [FinTM2.step,cfg,done,program,TM2.step,TM2.stepAux,upd0]
lemma clear_cons (t : Bool) (ys acc : List Bool) :
    program.machine.step (cfg 5 false (t::ys) [] [] acc [])=some (cfg 5 false ys [] [] acc []) := by
  simp [FinTM2.step,cfg,program,TM2.step,TM2.stepAux,upd0]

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


namespace OAI

namespace MetricKMedianRecovery.BitMachine

section
open Turing Turing.TM2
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

noncomputable def multiplication : Turing.TapePoly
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
      (try split_ifs) <;> rfl
  simp_rw [he]
  convert hh using 1
  funext x
  dsimp [mag,Function.comp_def]
  simp only [decide_eq_true_eq]


noncomputable def addition : Turing.TapePoly
    (fun p : ℤ×ℤ=>pairBits (encode p.1,encode p.2)) encode (fun p=>p.1+p.2) :=
  add_computes.reencode _ _ (fun p=>by
    simp only [pairBits,extractPrefix_pair,discardPrefix_pair,encode_decode])

end Signed
end MetricKMedianRecovery.BitMachine

end OAI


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

noncomputable def subtraction : Turing.TapePoly
    (fun p : ℤ×ℤ=>pairBits (encode p.1,encode p.2)) encode (fun p=>p.1-p.2) := by
  have hh := add extractPrefix_computes (neg discardPrefix_computes)
  apply hh.reencode
  intro p
  simp only [pairBits,extractPrefix_pair,discardPrefix_pair,encode_decode,sub_eq_add_neg]

noncomputable def multiplication : Turing.TapePoly
    (fun p : ℤ×ℤ=>pairBits (encode p.1,encode p.2)) encode (fun p=>p.1*p.2) :=
  mul_computes.reencode _ _ (fun p=>by
    simp only [pairBits,extractPrefix_pair,discardPrefix_pair,encode_decode])

noncomputable def lessEqual : Turing.TapePoly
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
      simp only [mkRat,dif_neg hd,Rat.normalize_eq,Signed.natAbs_signed,
        Signed.signed_div_nat s n (Nat.gcd n d) (Nat.gcd_dvd_left n d)]
    have hd' : (mkRat (Signed.signed s n) d).den=d/Nat.gcd n d := by
      simp only [mkRat,dif_neg hd,Rat.normalize_eq,Signed.natAbs_signed]
    change (if d=0 then _ else _)=_
    rw [if_neg hd]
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

noncomputable def normalize : Turing.TapePoly
    (fun p : ℤ×ℕ=>pairBits (Signed.encode p.1,p.2.bits)) encode (fun p=>mkRat p.1 p.2) :=
  normalize_computes.reencode _ _ (fun p=>by
    simp only [decode,numerator,denominator,pairBits,extractPrefix_pair,discardPrefix_pair,
      Signed.encode_decode,value_bits])

end BinaryRational
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
@[simp] lemma extractPrefix_pairBits (x y : List Bool) : extractPrefix (pairBits (x,y))=x := extractPrefix_pair x y
@[simp] lemma discardPrefix_pairBits (x y : List Bool) : discardPrefix (pairBits (x,y))=y := discardPrefix_pair x y
@[simp] lemma Signed.sign_encode (z : ℤ) : Signed.sign (Signed.encode z)=decide (z<0) := rfl
namespace BinaryRational

@[simp] lemma numerator_encode (x : ℚ) : numerator (encode x)=Signed.encode x.num := extractPrefix_pair _ _
@[simp] lemma denominator_encode (x : ℚ) : denominator (encode x)=x.den.bits := discardPrefix_pair _ _
@[simp] lemma decode_pair (n : ℤ) (d : ℕ) : decode (pairBits (Signed.encode n,d.bits))=mkRat n d := by
  simp only [decode,numerator,denominator,extractPrefix_pairBits,discardPrefix_pairBits,
    Signed.encode_decode,value_bits]

def leftNum (x : List Bool) : List Bool := numerator (extractPrefix x)
def rightNum (x : List Bool) : List Bool := numerator (discardPrefix x)
def leftDen (x : List Bool) : List Bool := denominator (extractPrefix x)
def rightDen (x : List Bool) : List Bool := denominator (discardPrefix x)
noncomputable def leftNum_computes : PolyComputes leftNum := extractPrefix_computes.comp numerator_computes
noncomputable def rightNum_computes : PolyComputes rightNum := discardPrefix_computes.comp numerator_computes
noncomputable def leftDen_computes : PolyComputes leftDen := extractPrefix_computes.comp denominator_computes
noncomputable def rightDen_computes : PolyComputes rightDen := discardPrefix_computes.comp denominator_computes

def rawMul (x : List Bool) : List Bool :=
  pairBits (Signed.encode (Signed.decode (leftNum x)*Signed.decode (rightNum x)),
    (value (leftDen x)*value (rightDen x)).bits)
def rawAdd (x : List Bool) : List Bool :=
  pairBits (Signed.encode (Signed.decode (leftNum x)*(value (rightDen x):ℤ)+
    Signed.decode (rightNum x)*(value (leftDen x):ℤ)),
    (value (leftDen x)*value (rightDen x)).bits)

noncomputable def rawMul_computes : PolyComputes rawMul :=
  (Signed.mul leftNum_computes rightNum_computes).pair (NatOps.mul leftDen_computes rightDen_computes)
noncomputable def rawAdd_computes : PolyComputes rawAdd := by
  have hl := Signed.mul leftNum_computes (Signed.cast_computes rightDen_computes)
  have hr := Signed.mul rightNum_computes (Signed.cast_computes leftDen_computes)
  have hn := Signed.add hl hr
  have hd := NatOps.mul leftDen_computes rightDen_computes
  have hh := hn.pair hd
  unfold rawAdd
  simpa only [Signed.encode_decode] using hh

def addWords : List Bool → List Bool := reduce ∘ rawAdd
def mulWords : List Bool → List Bool := reduce ∘ rawMul
noncomputable def addWords_computes : PolyComputes addWords := rawAdd_computes.comp reduce_computes
noncomputable def mulWords_computes : PolyComputes mulWords := rawMul_computes.comp reduce_computes

lemma addWords_pair (x y : ℚ) : addWords (pairBits (encode x,encode y))=encode (x+y) := by
  have h := Rat.mkRat_add_mkRat x.num y.num x.den_nz y.den_nz
  simp only [Rat.mkRat_self] at h
  simp only [addWords,Function.comp_apply,reduce_correct,rawAdd,leftNum,rightNum,leftDen,rightDen,
    extractPrefix_pairBits,discardPrefix_pairBits,numerator_encode,denominator_encode,
    Signed.encode_decode,value_bits,decode_pair]
  change encode (mkRat (x.num*(y.den:ℤ)+y.num*(x.den:ℤ)) (x.den*y.den))=encode (x+y)
  rw [← h]

lemma mulWords_pair (x y : ℚ) : mulWords (pairBits (encode x,encode y))=encode (x*y) := by
  simp only [mulWords,Function.comp_apply,reduce_correct,rawMul,leftNum,rightNum,leftDen,rightDen,
    extractPrefix_pairBits,discardPrefix_pairBits,numerator_encode,denominator_encode,
    Signed.encode_decode,value_bits,decode_pair]
  rw [← Rat.mul_eq_mkRat]

noncomputable def addition : Turing.TapePoly
    (fun p : ℚ×ℚ=>pairBits (encode p.1,encode p.2)) encode (fun p=>p.1+p.2) :=
  addWords_computes.reencode _ _ (fun p=>addWords_pair p.1 p.2)
noncomputable def multiplication : Turing.TapePoly
    (fun p : ℚ×ℚ=>pairBits (encode p.1,encode p.2)) encode (fun p=>p.1*p.2) :=
  mulWords_computes.reencode _ _ (fun p=>mulWords_pair p.1 p.2)

def leWords (x : List Bool) : List Bool :=
  [decide (Signed.decode (leftNum x)*(value (rightDen x):ℤ) ≤
    Signed.decode (rightNum x)*(value (leftDen x):ℤ))]
noncomputable def leWords_computes : PolyComputes leWords := by
  have hl := Signed.mul leftNum_computes (Signed.cast_computes rightDen_computes)
  have hr := Signed.mul rightNum_computes (Signed.cast_computes leftDen_computes)
  have hh := Signed.le hl hr
  unfold leWords
  simpa only [Signed.encode_decode] using hh
lemma leWords_pair (x y : ℚ) : leWords (pairBits (encode x,encode y))=[decide (x≤y)] := by
  simp only [leWords,leftNum,rightNum,leftDen,rightDen,extractPrefix_pairBits,discardPrefix_pairBits,
    numerator_encode,denominator_encode,Signed.encode_decode,value_bits,Rat.le_iff]
noncomputable def lessEqual : Turing.TapePoly
    (fun p : ℚ×ℚ=>pairBits (encode p.1,encode p.2)) (fun b:Bool=>[b]) (fun p=>decide (p.1≤p.2)) :=
  leWords_computes.reencode _ _ (fun p=>leWords_pair p.1 p.2)

def negWords (x : List Bool) : List Bool :=
  pairBits (Signed.encode (-Signed.decode (numerator x)),denominator x)
noncomputable def negWords_computes : PolyComputes negWords :=
  (Signed.neg numerator_computes).pair denominator_computes
lemma negWords_encode (x : ℚ) : negWords (encode x)=encode (-x) := by
  simp only [negWords,numerator_encode,denominator_encode,Signed.encode_decode]
  simp only [encode,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den]
noncomputable def negation : Turing.TapePoly encode encode (fun x:ℚ=>-x) :=
  negWords_computes.reencode _ _ negWords_encode

lemma signed_sign (z : ℤ) (d : ℕ) (hz : z≠0) :
    Signed.signed (decide (z<0)) d=z.sign*(d:ℤ) := by
  by_cases h : z<0
  · simp only [h,decide_true,Signed.signed,ite_true,Int.sign_eq_neg_one_of_neg h,neg_one_mul]
  · have hp : 0<z := by omega
    simp only [h,decide_false,Signed.signed,Bool.false_eq_true,ite_false,Int.sign_eq_one_of_pos hp,one_mul]

def rawInv (x : List Bool) : List Bool :=
  pairBits (Signed.pack (Signed.sign (numerator x)) (value (denominator x)).bits,
    (Signed.mag (numerator x)).bits)
def invWords : List Bool → List Bool := reduce ∘ rawInv
noncomputable def rawInv_computes : PolyComputes rawInv := by
  have hs := numerator_computes.comp Signed.sign_computes
  have hd := denominator_computes.comp BinaryArithmetic.normalize_computes
  have hn := (numerator_computes.comp tail_computes).comp BinaryArithmetic.normalize_computes
  have hh := (Signed.pack_computes hs hd).pair hn
  unfold rawInv Signed.mag
  simpa only [Function.comp_def,normalize_eq_bits] using hh
noncomputable def invWords_computes : PolyComputes invWords := rawInv_computes.comp reduce_computes
lemma invWords_encode (x : ℚ) : invWords (encode x)=encode x⁻¹ := by
  simp only [invWords,Function.comp_apply,reduce_correct,rawInv,numerator_encode,denominator_encode,
    Signed.encode_mag,Signed.sign_encode,value_bits,
    Signed.pack_bits,decode_pair]
  by_cases hz : x.num=0
  · have hx : x=0 := Rat.num_eq_zero.mp hz
    subst x
    simp only [Rat.num_zero,Int.natAbs_zero,Rat.mkRat_zero,inv_zero]
  · rw [signed_sign x.num x.den hz]
    apply congrArg encode
    rw [Rat.inv_def']
    cases e : x.num with
    | ofNat a =>
      have ha : a ≠ 0 := by intro h; apply hz; rw [e,h]; rfl
      simp [Rat.divInt, Int.sign_eq_one_of_pos (show (a : ℤ) > 0 by omega),ha]
    | negSucc a => simp [Rat.divInt, Rat.normalize_eq_mkRat]
noncomputable def inverse : Turing.TapePoly encode encode (fun x:ℚ=>x⁻¹) :=
  invWords_computes.reencode _ _ invWords_encode

end BinaryRational
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace UnaryTake

def pack (a : Bool) (c d o : List Bool) : List Bool := a::pairBits (c,pairBits (d,o))
@[simp] lemma head_pack (a : Bool) (c d o : List Bool) : (pack a c d o).head?=some a := rfl
def counter (x : List Bool) := extractPrefix x.tail
def data (x : List Bool) := extractPrefix (discardPrefix x.tail)
def output (x : List Bool) := discardPrefix (discardPrefix x.tail)
@[simp] lemma counter_pack (a : Bool) (c d o : List Bool) : counter (pack a c d o)=c := by
  simp only [counter,pack,List.tail_cons,extractPrefix_pairBits]
@[simp] lemma data_pack (a : Bool) (c d o : List Bool) : data (pack a c d o)=d := by
  simp only [data,pack,List.tail_cons,extractPrefix_pairBits,discardPrefix_pairBits]
@[simp] lemma output_pack (a : Bool) (c d o : List Bool) : output (pack a c d o)=o := by
  simp only [output,pack,List.tail_cons,discardPrefix_pairBits]
lemma length_pack (a : Bool) (c d o : List Bool) :
    (pack a c d o).length=2*c.length+2*d.length+o.length+3 := by
  simp only [pack,List.length_cons,pairBits_length]; omega
noncomputable def counter_computes : PolyComputes counter := tail_computes.comp extractPrefix_computes
noncomputable def data_computes : PolyComputes data :=
  (tail_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def output_computes : PolyComputes output :=
  (tail_computes.comp discardPrefix_computes).comp discardPrefix_computes
noncomputable def pack_computes {c d o : List Bool → List Bool} (a : Bool)
    (hc : PolyComputes c) (hd : PolyComputes d) (ho : PolyComputes o) :
    PolyComputes (fun x=>pack a (c x) (d x) (o x)) :=
  (const_computes [a]).append (hc.pair (hd.pair ho))

def step (x : List Bool) : List Bool :=
  if counter x=[] then pack false [] (data x) (output x)
  else pack true (counter x).tail (data x).tail
    (if data x=[] then output x else (data x).head?.getD false::output x)
noncomputable def step_computes : PolyComputes step := by
  have hc := counter_computes.comp isEmpty_computes
  have hd := data_computes.comp isEmpty_computes
  have ho := hd.cond output_computes ((data_computes.comp head_computes).append output_computes)
  have ht := pack_computes true (counter_computes.comp tail_computes)
    (data_computes.comp tail_computes) ho
  have hh := hc.cond (pack_computes false (const_computes []) data_computes output_computes) ht
  unfold step
  simpa only [Function.comp_def,decide_eq_true_eq,List.singleton_append] using hh

def next := While.next step
def mass (x : List Bool) : ℕ := (counter x).length+(data x).length+(output x).length
def rank (x : List Bool) : ℕ := if x.head?=some true then (counter x).length+1 else 0
lemma projection_bounds (x : List Bool) :
    (counter x).length ≤ x.length ∧ (data x).length ≤ x.length ∧ (output x).length ≤ x.length := by
  have h0 : x.tail.length ≤ x.length := by simp only [List.length_tail]; omega
  have h1 := ProductBits.projections_length x.tail
  have h2 := ProductBits.projections_length (discardPrefix x.tail)
  dsimp only [counter,data,output]; omega
lemma mass_next (x : List Bool) : mass (next x) ≤ mass x := by
  unfold next While.next
  split_ifs
  · unfold step
    by_cases hc : counter x=[]
    · rw [if_pos hc]
      simp only [mass,counter_pack,data_pack,output_pack,List.length_nil]
      omega
    · rw [if_neg hc]
      have hp := List.length_pos_iff.mpr hc
      split_ifs <;> simp only [mass,counter_pack,data_pack,output_pack,List.length_tail,List.length_cons] <;> omega
  · exact le_rfl
lemma length_next (x : List Bool) : (next x).length ≤ max x.length (2*mass (next x)+3) := by
  unfold next While.next
  split_ifs
  · unfold step
    split_ifs <;> simp only [length_pack,mass,counter_pack,data_pack,output_pack,
      List.length_nil,List.length_tail,List.length_cons] <;> omega
  · exact Nat.le_max_left _ _
lemma rank_next (x : List Bool) : rank (next x) ≤ rank x-1 := by
  unfold next While.next
  split_ifs with hx
  · unfold step
    by_cases hc : counter x=[]
    · rw [if_pos hc]
      simp only [rank,head_pack,Option.some.injEq,Bool.false_eq_true,ite_false,Nat.zero_le]
    · rw [if_neg hc]
      have hp : 0<(counter x).length := List.length_pos_iff.mpr hc
      simp only [rank,head_pack,ite_true,counter_pack,List.length_tail,hx]
      omega
  · simp only [rank,hx,ite_false,Nat.zero_sub,Nat.le_refl]
lemma iterate_bounds (x : List Bool) (j : ℕ) :
    mass (next^[j] x) ≤ mass x ∧ (next^[j] x).length ≤ x.length+2*mass x+3 ∧
    rank (next^[j] x) ≤ rank x-j := by
  induction j with
  | zero => simp only [Function.iterate_zero_apply,Nat.sub_zero,Nat.le_refl,true_and,and_true]; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hm := mass_next (next^[j] x)
    have hl := length_next (next^[j] x)
    have hr := rank_next (next^[j] x)
    refine ⟨hm.trans ih.1,?_,?_⟩
    · apply hl.trans; apply max_le ih.2.1; omega
    · omega
lemma stop (x : List Bool) : (next^[rank x] x).head?≠some true := by
  have hh := (iterate_bounds x (rank x)).2.2
  simp only [Nat.sub_self,Nat.le_zero] at hh
  intro hp
  change (if (next^[rank x] x).head?=some true then _ else 0)=0 at hh
  rw [if_pos hp] at hh
  omega
noncomputable def loop_computes : PolyComputes (fun x=>next^[rank x] x) := by
  apply step_computes.whileLoop rank (Polynomial.X+1) (7*Polynomial.X+3)
  · intro x
    have h := (projection_bounds x).1
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    unfold rank; split_ifs <;> omega
  · intro x j _
    have h := (iterate_bounds x j).2.1
    obtain ⟨hc,hd,ho⟩ := projection_bounds x
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    change (next^[j] x).length ≤ _
    unfold mass at h
    omega
  · exact stop

lemma next_nil (d o : List Bool) : next (pack true [] d o)=pack false [] d o := by
  simp only [next,While.next,pack,List.head?_cons,ite_true,step,counter,List.tail_cons,
    extractPrefix_pairBits,data,discardPrefix_pairBits,output]
lemma next_cons (b : Bool) (c d o : List Bool) : next (pack true (b::c) d o)=
    pack true c d.tail (if d=[] then o else d.head?.getD false::o) := by
  simp only [next,While.next,pack,List.head?_cons,ite_true,step,counter,List.tail_cons,
    extractPrefix_pairBits,reduceCtorEq,ite_false,data,discardPrefix_pairBits,output]
lemma loop_spec (c d o : List Bool) : next^[c.length+1] (pack true c d o)=
    pack false [] (d.drop c.length) ((d.take c.length).reverse++o) := by
  induction c generalizing d o with
  | nil => simp only [List.length_nil,Nat.zero_add,Function.iterate_one,next_nil,
      List.drop_zero,List.take_zero,List.reverse_nil,List.nil_append]
  | cons b c ih =>
    rw [List.length_cons,show c.length+1+1=(c.length+1)+1 from rfl,
      Function.iterate_succ_apply,next_cons,ih]
    cases d with
    | nil => simp only [List.tail_nil,ite_true,List.drop_nil,List.take_nil,List.reverse_nil,List.nil_append]
    | cons a d => simp only [List.tail_cons,reduceCtorEq,ite_false,List.head?_cons,Option.getD_some,
        List.drop_succ_cons,List.take_succ_cons,List.reverse_cons,List.append_assoc,List.singleton_append]

def takeWords (x : List Bool) : List Bool := (discardPrefix x).take (extractPrefix x).length
noncomputable def takeWords_computes : PolyComputes takeWords := by
  have hi := pack_computes true extractPrefix_computes discardPrefix_computes (const_computes [])
  have hh := ((hi.comp loop_computes).comp output_computes).comp reverse_computes
  convert hh using 1
  funext x
  simp only [Function.comp_apply,rank,pack,List.head?_cons,ite_true,counter,List.tail_cons,
    extractPrefix_pairBits]
  change takeWords x=(output (next^[(extractPrefix x).length+1]
    (pack true (extractPrefix x) (discardPrefix x) []))).reverse
  rw [loop_spec,output_pack,List.append_nil,List.reverse_reverse]
  rfl

end UnaryTake
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations UnaryTake
namespace BoundedIteration

def step (f : List Bool → List Bool) (x : List Bool) : List Bool :=
  if counter x=[] then pack false [] (data x) (output x)
  else pack true (counter x).tail (data x) ((f (output x)).take (data x).length)
noncomputable def step_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (step f) := by
  have hu := (data_computes.pair (output_computes.comp hf)).comp takeWords_computes
  have ht := pack_computes true (counter_computes.comp tail_computes) data_computes hu
  have hh := (counter_computes.comp isEmpty_computes).cond
    (pack_computes false (const_computes []) data_computes output_computes) ht
  unfold step
  simpa only [Function.comp_def,takeWords,extractPrefix_pairBits,discardPrefix_pairBits,
    decide_eq_true_eq] using hh

def next (f : List Bool → List Bool) := While.next (step f)
lemma data_next (f : List Bool → List Bool) (x : List Bool) : data (next f x)=data x := by
  unfold next While.next; split_ifs
  · unfold step; split_ifs <;> simp only [data_pack]
  · rfl
lemma counter_next (f : List Bool → List Bool) (x : List Bool) :
    (counter (next f x)).length ≤ (counter x).length := by
  unfold next While.next; split_ifs
  · unfold step; split_ifs <;> simp only [counter_pack,List.length_nil,List.length_tail] <;> omega
  · exact le_rfl
lemma output_next (f : List Bool → List Bool) (x : List Bool) :
    (output (next f x)).length ≤ max (output x).length (data x).length := by
  unfold next While.next; split_ifs
  · unfold step; split_ifs
    · simp only [output_pack]; exact Nat.le_max_left _ _
    · simp only [output_pack,List.length_take]; omega
  · exact Nat.le_max_left _ _
lemma length_next (f : List Bool → List Bool) (x : List Bool) :
    (next f x).length ≤ max x.length
      (2*(counter (next f x)).length+2*(data (next f x)).length+(output (next f x)).length+3) := by
  unfold next While.next; split_ifs
  · unfold step; split_ifs <;> simp only [length_pack,counter_pack,data_pack,output_pack] <;> omega
  · exact Nat.le_max_left _ _
lemma rank_next (f : List Bool → List Bool) (x : List Bool) : rank (next f x) ≤ rank x-1 := by
  unfold next While.next; split_ifs with hx
  · unfold step
    by_cases hc : counter x=[]
    · rw [if_pos hc]
      simp only [rank,head_pack,Option.some.injEq,Bool.false_eq_true,ite_false,Nat.zero_le]
    · rw [if_neg hc]
      have hp := List.length_pos_iff.mpr hc
      simp only [rank,head_pack,ite_true,counter_pack,List.length_tail,hx]
      omega
  · simp only [rank,hx,ite_false,Nat.zero_sub,Nat.le_refl]

lemma iterate_bounds (f : List Bool → List Bool) (x : List Bool) (j : ℕ) :
    (counter ((next f)^[j] x)).length ≤ (counter x).length ∧
    data ((next f)^[j] x)=data x ∧
    (output ((next f)^[j] x)).length ≤ max (output x).length (data x).length ∧
    ((next f)^[j] x).length ≤ x.length+2*(counter x).length+3*(data x).length+(output x).length+3 ∧
    rank ((next f)^[j] x) ≤ rank x-j := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.sub_zero,Nat.le_refl,true_and,and_true]
    exact ⟨Nat.le_max_left _ _,by omega⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hc := counter_next f ((next f)^[j] x)
    have hd := data_next f ((next f)^[j] x)
    have ho := output_next f ((next f)^[j] x)
    have hl := length_next f ((next f)^[j] x)
    have hr := rank_next f ((next f)^[j] x)
    rw [ih.2.1] at hd ho
    refine ⟨hc.trans ih.1,hd,?_,?_,?_⟩
    · omega
    · apply hl.trans; apply max_le ih.2.2.2.1
      rw [hd]
      omega
    · omega
lemma stop (f : List Bool → List Bool) (x : List Bool) : ((next f)^[rank x] x).head?≠some true := by
  have hh := (iterate_bounds f x (rank x)).2.2.2.2
  simp only [Nat.sub_self,Nat.le_zero] at hh
  intro hp
  change (if ((next f)^[rank x] x).head?=some true then _ else 0)=0 at hh
  rw [if_pos hp] at hh; omega
noncomputable def loop_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x=>(next f)^[rank x] x) := by
  apply (step_computes hf).whileLoop rank (Polynomial.X+1) (7*Polynomial.X+3)
  · intro x
    have h := (projection_bounds x).1
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    unfold rank; split_ifs <;> omega
  · intro x j _
    have h := (iterate_bounds f x j).2.2.2.1
    obtain ⟨hc,hd,ho⟩ := projection_bounds x
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    change ((next f)^[j] x).length ≤ _
    omega
  · exact stop f

lemma next_nil (f : List Bool → List Bool) (d o : List Bool) :
    next f (pack true [] d o)=pack false [] d o := by
  simp only [next,While.next,head_pack,ite_true,step,counter_pack,data_pack,output_pack]
lemma next_cons (f : List Bool → List Bool) (b : Bool) (c d o : List Bool) :
    next f (pack true (b::c) d o)=pack true c d ((f o).take d.length) := by
  simp only [next,While.next,head_pack,ite_true,step,counter_pack,reduceCtorEq,ite_false,
    data_pack,output_pack,List.tail_cons]
lemma loop_spec (f : List Bool → List Bool) (c d o : List Bool) :
    (next f)^[c.length+1] (pack true c d o)=
    pack false [] d ((fun s=>(f s).take d.length)^[c.length] o) := by
  induction c generalizing o with
  | nil => simp only [List.length_nil,Nat.zero_add,Function.iterate_one,next_nil,
      Function.iterate_zero_apply]
  | cons b c ih =>
    rw [List.length_cons,Function.iterate_succ_apply,next_cons,ih,Function.iterate_succ_apply]

def run (f : List Bool → List Bool) (x : List Bool) : List Bool :=
  (fun s=>(f s).take (extractPrefix (discardPrefix x)).length)^[(extractPrefix x).length]
    (discardPrefix (discardPrefix x))
noncomputable def run_computes {f : List Bool → List Bool} (hf : PolyComputes f) : PolyComputes (run f) := by
  have hi := pack_computes true extractPrefix_computes
    (discardPrefix_computes.comp extractPrefix_computes)
    (discardPrefix_computes.comp discardPrefix_computes)
  have hh := (hi.comp (loop_computes hf)).comp output_computes
  convert hh using 1
  funext x
  simp only [Function.comp_apply,rank,head_pack,ite_true,counter_pack,loop_spec,output_pack]
  rfl
lemma run_pair (f : List Bool → List Bool) (c d s : List Bool) :
    run f (pairBits (c,pairBits (d,s)))=(fun s=>(f s).take d.length)^[c.length] s := by
  simp only [run,extractPrefix_pairBits,discardPrefix_pairBits]
lemma clamp_iterate_eq (f : List Bool → List Bool) (d n : ℕ) (s : List Bool)
    (h : ∀ j, j ≤ n → (f^[j] s).length ≤ d) :
    (fun s=>(f s).take d)^[n] s=f^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (fun j hj=>h j (by omega))]
    simpa only [Function.iterate_succ_apply'] using List.take_of_length_le (by simpa only [Function.iterate_succ_apply'] using h (n+1) le_rfl)
lemma run_eq (f : List Bool → List Bool) (c d s : List Bool)
    (h : ∀ j, j ≤ c.length → (f^[j] s).length ≤ d.length) :
    run f (pairBits (c,pairBits (d,s)))=f^[c.length] s := by
  rw [run_pair]; exact clamp_iterate_eq f d.length c.length s h

end BoundedIteration
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations UnaryTake
namespace RepeatedAppend

def copies : ℕ → List Bool → List Bool
  | 0,_=>[]
  | n+1,d=>copies n d++d
lemma length_copies (n : ℕ) (d : List Bool) : (copies n d).length=n*d.length := by
  induction n with
  | zero => simp only [copies,List.length_nil,Nat.zero_mul]
  | succ n ih => simp only [copies,List.length_append,ih,Nat.add_mul,Nat.one_mul]

def step (x : List Bool) : List Bool :=
  if counter x=[] then pack false [] (data x) (output x)
  else pack true (counter x).tail (data x) (data x++output x)
noncomputable def step_computes : PolyComputes step := by
  have ht := pack_computes true (counter_computes.comp tail_computes) data_computes
    (data_computes.append output_computes)
  have hh := (counter_computes.comp isEmpty_computes).cond
    (pack_computes false (const_computes []) data_computes output_computes) ht
  unfold step
  simpa only [Function.comp_def,decide_eq_true_eq] using hh

def next := While.next step
lemma data_next (x : List Bool) : data (next x)=data x := by
  unfold next While.next; split_ifs
  · unfold step; split_ifs <;> simp only [data_pack]
  · rfl
lemma counter_next (x : List Bool) : (counter (next x)).length ≤ (counter x).length := by
  unfold next While.next; split_ifs
  · unfold step; split_ifs <;> simp only [counter_pack,List.length_nil,List.length_tail] <;> omega
  · exact le_rfl
lemma output_next (x : List Bool) : (output (next x)).length ≤ (output x).length+(data x).length := by
  unfold next While.next; split_ifs
  · unfold step; split_ifs <;> simp only [output_pack,List.length_append] <;> omega
  · omega
lemma length_next (x : List Bool) :
    (next x).length ≤ max x.length
      (2*(counter (next x)).length+2*(data (next x)).length+(output (next x)).length+3) := by
  unfold next While.next; split_ifs
  · unfold step; split_ifs <;> simp only [length_pack,counter_pack,data_pack,output_pack] <;> omega
  · exact Nat.le_max_left _ _
lemma rank_next (x : List Bool) : rank (next x) ≤ rank x-1 := by
  unfold next While.next; split_ifs with hx
  · unfold step
    by_cases hc : counter x=[]
    · rw [if_pos hc]
      simp only [rank,head_pack,Option.some.injEq,Bool.false_eq_true,ite_false,Nat.zero_le]
    · rw [if_neg hc]
      have hp := List.length_pos_iff.mpr hc
      simp only [rank,head_pack,ite_true,counter_pack,List.length_tail,hx]
      omega
  · simp only [rank,hx,ite_false,Nat.zero_sub,Nat.le_refl]
lemma iterate_bounds (x : List Bool) (j : ℕ) :
    (counter (next^[j] x)).length ≤ (counter x).length ∧ data (next^[j] x)=data x ∧
    (output (next^[j] x)).length ≤ (output x).length+j*(data x).length ∧
    (next^[j] x).length ≤ x.length+2*(counter x).length+2*(data x).length+(output x).length+
      j*(data x).length+3 ∧ rank (next^[j] x) ≤ rank x-j := by
  induction j with
  | zero => simp only [Function.iterate_zero_apply,Nat.sub_zero,Nat.le_refl,Nat.zero_mul,
      Nat.add_zero,true_and,and_true]; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hc := counter_next (next^[j] x)
    have hd := data_next (next^[j] x)
    have ho := output_next (next^[j] x)
    have hl := length_next (next^[j] x)
    have hr := rank_next (next^[j] x)
    rw [ih.2.1] at hd ho
    refine ⟨hc.trans ih.1,hd,?_,?_,?_⟩
    · nlinarith [ih.2.2.1]
    · apply hl.trans; apply max_le
      · nlinarith [ih.2.2.2.1]
      · rw [hd]; nlinarith [ih.1,ih.2.2.1]
    · omega
lemma stop (x : List Bool) : (next^[rank x] x).head?≠some true := by
  have hh := (iterate_bounds x (rank x)).2.2.2.2
  simp only [Nat.sub_self,Nat.le_zero] at hh
  intro hp
  change (if (next^[rank x] x).head?=some true then _ else 0)=0 at hh
  rw [if_pos hp] at hh; omega
noncomputable def loop_computes : PolyComputes (fun x=>next^[rank x] x) := by
  apply step_computes.whileLoop rank (Polynomial.X+1) (20*(Polynomial.X+1)^2)
  · intro x
    have h := (projection_bounds x).1
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    unfold rank; split_ifs <;> omega
  · intro x j hj
    have h := (iterate_bounds x j).2.2.2.1
    obtain ⟨hc,hd,ho⟩ := projection_bounds x
    have hr : rank x ≤ x.length+1 := by unfold rank; split_ifs <;> omega
    have hjd : j*(data x).length ≤ (x.length+1)*x.length := Nat.mul_le_mul (hj.trans hr) hd
    simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    change (next^[j] x).length ≤ _
    nlinarith
  · exact stop
lemma next_nil (d o : List Bool) : next (pack true [] d o)=pack false [] d o := by
  simp only [next,While.next,head_pack,ite_true,step,counter_pack,data_pack,output_pack]
lemma next_cons (b : Bool) (c d o : List Bool) :
    next (pack true (b::c) d o)=pack true c d (d++o) := by
  simp only [next,While.next,head_pack,ite_true,step,counter_pack,reduceCtorEq,ite_false,
    data_pack,output_pack,List.tail_cons]
lemma loop_spec (c d o : List Bool) : next^[c.length+1] (pack true c d o)=
    pack false [] d (copies c.length d++o) := by
  induction c generalizing o with
  | nil => simp only [List.length_nil,Nat.zero_add,Function.iterate_one,next_nil,copies,List.nil_append]
  | cons b c ih => rw [List.length_cons,Function.iterate_succ_apply,next_cons,ih,copies,List.append_assoc]

def run (x : List Bool) : List Bool := copies (extractPrefix x).length (discardPrefix x)
noncomputable def run_computes : PolyComputes run := by
  have hi := pack_computes true extractPrefix_computes discardPrefix_computes (const_computes [])
  have hh := (hi.comp loop_computes).comp output_computes
  convert hh using 1
  funext x
  simp only [Function.comp_apply,rank,head_pack,ite_true,counter_pack,loop_spec,output_pack,List.append_nil]
  rfl
lemma run_pair (c d : List Bool) : run (pairBits (c,d))=copies c.length d := by
  simp only [run,extractPrefix_pairBits,discardPrefix_pairBits]

end RepeatedAppend

structure PolynomialCounter (P : Polynomial ℕ) where
  word : List Bool → List Bool
  computes : PolyComputes word
  word_length : ∀ x,(word x).length=P.eval x.length
namespace PolynomialCounter
noncomputable def constant (n : ℕ) : PolynomialCounter (Polynomial.C n) where
  word _ := List.replicate n false
  computes := const_computes (List.replicate n false)
  word_length x := by simp only [List.length_replicate,Polynomial.eval_C]
noncomputable def identity : PolynomialCounter Polynomial.X where
  word := id
  computes := id_computes
  word_length x := by simp only [id_eq,Polynomial.eval_X]
noncomputable def add {P Q : Polynomial ℕ} (p : PolynomialCounter P) (q : PolynomialCounter Q) :
    PolynomialCounter (P+Q) where
  word x := p.word x++q.word x
  computes := p.computes.append q.computes
  word_length x := by simp only [List.length_append,p.word_length,q.word_length,Polynomial.eval_add]
noncomputable def mul {P Q : Polynomial ℕ} (p : PolynomialCounter P) (q : PolynomialCounter Q) :
    PolynomialCounter (P*Q) where
  word x := RepeatedAppend.copies (p.word x).length (q.word x)
  computes := by
    have hh := (p.computes.pair q.computes).comp RepeatedAppend.run_computes
    simpa only [Function.comp_def,RepeatedAppend.run_pair] using hh
  word_length x := by simp only [RepeatedAppend.length_copies,p.word_length,q.word_length,Polynomial.eval_mul]

theorem nonempty (P : Polynomial ℕ) : Nonempty (PolynomialCounter P) := by
  induction P using Polynomial.induction_on with
  | C n => exact ⟨constant n⟩
  | add P Q hp hq => obtain ⟨p⟩ := hp; obtain ⟨q⟩ := hq; exact ⟨p.add q⟩
  | monomial n a ih =>
    obtain ⟨p⟩ := ih
    rw [pow_succ,←mul_assoc]
    exact ⟨p.mul identity⟩
noncomputable def choose (P : Polynomial ℕ) : PolynomialCounter P := Classical.choice (nonempty P)
end PolynomialCounter

namespace BoundedIteration

def polynomialRun (f : List Bool → List Bool) (Q R : Polynomial ℕ) (x : List Bool) : List Bool :=
  (fun s=>(f s).take (R.eval x.length))^[Q.eval x.length] x
noncomputable def polynomialRun_computes {f : List Bool → List Bool} (hf : PolyComputes f)
    (Q R : Polynomial ℕ) : PolyComputes (polynomialRun f Q R) := by
  let q := PolynomialCounter.choose Q
  let r := PolynomialCounter.choose R
  have hh := (q.computes.pair (r.computes.pair id_computes)).comp (run_computes hf)
  unfold polynomialRun
  simpa only [Function.comp_def,run_pair,q.word_length,r.word_length,id_eq] using hh
lemma polynomialRun_eq (f : List Bool → List Bool) (Q R : Polynomial ℕ) (x : List Bool)
    (h : ∀ j, j ≤ Q.eval x.length → (f^[j] x).length ≤ R.eval x.length) :
    polynomialRun f Q R x=f^[Q.eval x.length] x :=
  clamp_iterate_eq f (R.eval x.length) (Q.eval x.length) x h
end BoundedIteration
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations UnaryTake

noncomputable def PolyComputes.lengthPolynomial {f : List Bool → List Bool} (hf : PolyComputes f) : Polynomial ℕ :=
  Polynomial.X+hf.time*Polynomial.C hf.program.maxPush
lemma PolyComputes.length_bound {f : List Bool → List Bool} (hf : PolyComputes f) (x : List Bool) :
    (f x).length ≤ hf.lengthPolynomial.eval x.length := by
  simpa only [PolyComputes.lengthPolynomial,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_C] using hf.program.output_length (hf.outputs x)

namespace WordList

def cons (w ws : List Bool) : List Bool := true::pairBits (w,ws)
def encode : List (List Bool) → List Bool
  | []=>[]
  | w::ws=>cons w (encode ws)
def head (x : List Bool) : List Bool := extractPrefix x.tail
def tail (x : List Bool) : List Bool := discardPrefix x.tail
@[simp] lemma head_cons (w ws : List Bool) : head (cons w ws)=w := by
  simp only [head,cons,List.tail_cons,extractPrefix_pairBits]
@[simp] lemma tail_cons (w ws : List Bool) : tail (cons w ws)=ws := by
  simp only [tail,cons,List.tail_cons,discardPrefix_pairBits]
lemma cons_ne_nil (w ws : List Bool) : cons w ws≠[] := List.cons_ne_nil _ _
lemma length_cons (w ws : List Bool) : (cons w ws).length=2*w.length+ws.length+2 := by
  simp only [cons,List.length_cons,pairBits_length]; omega
lemma length_encode (ws : List (List Bool)) :
    (encode ws).length=2*(ws.map List.length).sum+2*ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [encode,length_cons,List.map_cons,List.sum_cons,List.length_cons,ih]; omega
lemma length_le_encode (ws : List (List Bool)) : ws.length ≤ (encode ws).length := by
  rw [length_encode]; omega
noncomputable def head_computes : PolyComputes head := tail_computes.comp extractPrefix_computes
noncomputable def tail_computes : PolyComputes tail :=
  WordOperations.tail_computes.comp discardPrefix_computes
noncomputable def cons_computes {h t : List Bool → List Bool} (hh : PolyComputes h) (ht : PolyComputes t) :
    PolyComputes (fun x=>cons (h x) (t x)) := (hh.pair ht).comp (prefix_computes true)
lemma head_length (x : List Bool) : (head x).length ≤ x.length := by
  have h := (ProductBits.projections_length x.tail).1
  simp only [List.length_tail] at h
  exact h.trans (Nat.sub_le _ _)
lemma tail_length (x : List Bool) : (tail x).length ≤ x.length-1 := by
  simpa only [tail,List.length_tail] using (ProductBits.projections_length x.tail).2

namespace ReverseMap

def step (f : List Bool → List Bool) (x : List Bool) : List Bool :=
  if counter x=[] then pack false [] (data x) (output x)
  else pack true (WordList.tail (counter x)) (data x)
    (cons (f (pairBits (data x,head (counter x)))) (output x))
noncomputable def step_computes {f : List Bool → List Bool} (hf : PolyComputes f) : PolyComputes (step f) := by
  have hn := (data_computes.pair (counter_computes.comp head_computes)).comp hf
  have ht := pack_computes true (counter_computes.comp tail_computes) data_computes
    (cons_computes hn output_computes)
  have hh := (counter_computes.comp isEmpty_computes).cond
    (pack_computes false (const_computes []) data_computes output_computes) ht
  unfold step
  simpa only [Function.comp_def,decide_eq_true_eq] using hh

def next (f : List Bool → List Bool) := While.next (step f)
lemma data_next (f : List Bool → List Bool) (x : List Bool) : data (next f x)=data x := by
  unfold next While.next; split_ifs
  · unfold step; split_ifs <;> simp only [data_pack]
  · rfl
lemma counter_next (f : List Bool → List Bool) (x : List Bool) :
    (counter (next f x)).length ≤ (counter x).length := by
  unfold next While.next; split_ifs
  · unfold step; split_ifs
    · simp only [counter_pack,List.length_nil,Nat.zero_le]
    · simp only [counter_pack]; exact (tail_length _).trans (Nat.sub_le _ _)
  · exact le_rfl
lemma output_next {f : List Bool → List Bool} (hf : PolyComputes f) (x : List Bool) :
    (output (next f x)).length ≤ (output x).length+
      2*hf.lengthPolynomial.eval (2*(data x).length+1+(counter x).length)+2 := by
  have hp := hf.length_bound (pairBits (data x,head (counter x)))
  rw [pairBits_length] at hp
  have hl := head_length (counter x)
  have hm := polynomial_monotone hf.lengthPolynomial (show
    2*(data x).length+1+(head (counter x)).length ≤ 2*(data x).length+1+(counter x).length by omega)
  dsimp only at hm hp
  unfold next While.next; split_ifs
  · unfold step; split_ifs <;> simp only [output_pack,length_cons] <;> omega
  · omega
lemma length_next (f : List Bool → List Bool) (x : List Bool) :
    (next f x).length ≤ max x.length
      (2*(counter (next f x)).length+2*(data (next f x)).length+(output (next f x)).length+3) := by
  unfold next While.next; split_ifs
  · unfold step; split_ifs <;> simp only [length_pack,counter_pack,data_pack,output_pack] <;> omega
  · exact Nat.le_max_left _ _
lemma rank_next (f : List Bool → List Bool) (x : List Bool) : rank (next f x) ≤ rank x-1 := by
  unfold next While.next; split_ifs with hx
  · unfold step
    by_cases hc : counter x=[]
    · rw [if_pos hc]
      simp only [rank,head_pack,Option.some.injEq,Bool.false_eq_true,ite_false,Nat.zero_le]
    · rw [if_neg hc]
      have hp := List.length_pos_iff.mpr hc
      have ht := tail_length (counter x)
      simp only [rank,head_pack,ite_true,counter_pack,hx]
      omega
  · simp only [rank,hx,ite_false,Nat.zero_sub,Nat.le_refl]

def growth (P : Polynomial ℕ) (x : List Bool) : ℕ := 2*P.eval (2*(data x).length+1+(counter x).length)+2
lemma iterate_bounds {f : List Bool → List Bool} (hf : PolyComputes f) (x : List Bool) (j : ℕ) :
    (counter ((next f)^[j] x)).length ≤ (counter x).length ∧ data ((next f)^[j] x)=data x ∧
    (output ((next f)^[j] x)).length ≤ (output x).length+j*growth hf.lengthPolynomial x ∧
    ((next f)^[j] x).length ≤ x.length+2*(counter x).length+2*(data x).length+(output x).length+
      j*growth hf.lengthPolynomial x+3 ∧ rank ((next f)^[j] x) ≤ rank x-j := by
  induction j with
  | zero => simp only [Function.iterate_zero_apply,Nat.sub_zero,Nat.le_refl,Nat.zero_mul,
      Nat.add_zero,true_and,and_true]; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hc := counter_next f ((next f)^[j] x)
    have hd := data_next f ((next f)^[j] x)
    have ho := output_next hf ((next f)^[j] x)
    have hl := length_next f ((next f)^[j] x)
    have hr := rank_next f ((next f)^[j] x)
    rw [ih.2.1] at hd ho
    have hm := polynomial_monotone hf.lengthPolynomial
      (Nat.add_le_add_left ih.1 (2*(data x).length+1))
    dsimp only at hm
    have hog : (output (next f ((next f)^[j] x))).length ≤
        (output ((next f)^[j] x)).length+growth hf.lengthPolynomial x := by unfold growth; omega
    refine ⟨hc.trans ih.1,hd,?_,?_,?_⟩
    · nlinarith [ih.2.2.1]
    · apply hl.trans; apply max_le
      · nlinarith [ih.2.2.2.1]
      · rw [hd]; nlinarith [ih.1,ih.2.2.1]
    · omega
lemma stop {f : List Bool → List Bool} (hf : PolyComputes f) (x : List Bool) :
    ((next f)^[rank x] x).head?≠some true := by
  have hh := (iterate_bounds hf x (rank x)).2.2.2.2
  simp only [Nat.sub_self,Nat.le_zero] at hh
  intro hp
  change (if ((next f)^[rank x] x).head?=some true then _ else 0)=0 at hh
  rw [if_pos hp] at hh; omega
noncomputable def loop_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x=>(next f)^[rank x] x) := by
  let P := hf.lengthPolynomial
  apply (step_computes hf).whileLoop rank (Polynomial.X+1)
    ((Polynomial.X+1)*(2*(P.comp (3*Polynomial.X+1))+2)+6*Polynomial.X+3)
  · intro x
    have h := (projection_bounds x).1
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    unfold rank; split_ifs <;> omega
  · intro x j hj
    have h := (iterate_bounds hf x j).2.2.2.1
    obtain ⟨hc,hd,ho⟩ := projection_bounds x
    have hr : rank x ≤ x.length+1 := by unfold rank; split_ifs <;> omega
    have hm := polynomial_monotone P (show 2*(data x).length+1+(counter x).length ≤ 3*x.length+1 by omega)
    dsimp only at hm
    have hg : growth P x ≤ 2*P.eval (3*x.length+1)+2 := by unfold growth; omega
    have hjg := Nat.mul_le_mul (hj.trans hr) hg
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_comp]
    change ((next f)^[j] x).length ≤ _
    change _ ≤ x.length+2*(counter x).length+2*(data x).length+(output x).length+j*growth P x+3 at h
    omega
  · exact stop hf

lemma next_nil (f : List Bool → List Bool) (d o : List Bool) :
    next f (pack true [] d o)=pack false [] d o := by
  simp only [next,While.next,head_pack,ite_true,step,counter_pack,data_pack,output_pack]
lemma next_cons (f : List Bool → List Bool) (w ws d o : List Bool) :
    next f (pack true (cons w ws) d o)=pack true ws d (cons (f (pairBits (d,w))) o) := by
  simp only [next,While.next,head_pack,ite_true,step,counter_pack,cons_ne_nil,ite_false,
    data_pack,output_pack,tail_cons,head_cons]
lemma loop_exact (f : List Bool → List Bool) (ws : List (List Bool)) (d : List Bool) (os : List (List Bool)) :
    (next f)^[ws.length+1] (pack true (encode ws) d (encode os))=
      pack false [] d (encode ((ws.map (fun w=>f (pairBits (d,w)))).reverse++os)) := by
  induction ws generalizing os with
  | nil => simp only [encode,List.length_nil,Nat.zero_add,Function.iterate_one,next_nil,
      List.map_nil,List.reverse_nil,List.nil_append]
  | cons w ws ih =>
    rw [List.length_cons,Function.iterate_succ_apply,encode,next_cons]
    change (next f)^[ws.length+1] (pack true (encode ws) d (encode (f (pairBits (d,w))::os)))=_
    rw [ih]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
lemma loop_spec (f : List Bool → List Bool) (ws : List (List Bool)) (d : List Bool) :
    (next f)^[(encode ws).length+1] (pack true (encode ws) d [])=
      pack false [] d (encode ((ws.map (fun w=>f (pairBits (d,w)))).reverse)) := by
  have hl := length_le_encode ws
  have hlen : (encode ws).length+1=((encode ws).length-ws.length)+(ws.length+1) := by omega
  rw [hlen,Function.iterate_add_apply]
  change (next f)^[_] ((next f)^[ws.length+1] (pack true (encode ws) d (encode [])))=_
  rw [loop_exact,List.append_nil]
  apply While.next_fixed
  exact (by decide : (some false:Option Bool)≠some true)

def run (f : List Bool → List Bool) (x : List Bool) : List Bool :=
  let s := pack true (discardPrefix x) (extractPrefix x) []
  output ((next f)^[rank s] s)
noncomputable def run_computes {f : List Bool → List Bool} (hf : PolyComputes f) : PolyComputes (run f) :=
  ((pack_computes true discardPrefix_computes extractPrefix_computes (const_computes [])).comp
    (loop_computes hf)).comp output_computes
lemma run_encode (f : List Bool → List Bool) (d : List Bool) (ws : List (List Bool)) :
    run f (pairBits (d,encode ws))=encode ((ws.map (fun w=>f (pairBits (d,w)))).reverse) := by
  simp only [run,extractPrefix_pairBits,discardPrefix_pairBits,rank,head_pack,ite_true,counter_pack,
    loop_spec,output_pack]
end ReverseMap

def reverse (x : List Bool) : List Bool := ReverseMap.run discardPrefix (pairBits ([],x))
noncomputable def reverse_computes : PolyComputes reverse :=
  ((const_computes []).pair id_computes).comp (ReverseMap.run_computes discardPrefix_computes)
lemma reverse_encode (ws : List (List Bool)) : reverse (encode ws)=encode ws.reverse := by
  simp only [reverse,ReverseMap.run_encode,discardPrefix_pairBits,List.map_id']
def mapWith (f : List Bool → List Bool) : List Bool → List Bool := reverse ∘ ReverseMap.run f
noncomputable def mapWith_computes {f : List Bool → List Bool} (hf : PolyComputes f) : PolyComputes (mapWith f) :=
  (ReverseMap.run_computes hf).comp reverse_computes
lemma mapWith_encode (f : List Bool → List Bool) (d : List Bool) (ws : List (List Bool)) :
    mapWith f (pairBits (d,encode ws))=encode (ws.map (fun w=>f (pairBits (d,w)))) := by
  simp only [mapWith,Function.comp_apply,ReverseMap.run_encode,reverse_encode,List.reverse_reverse]

end WordList
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine

section
open WordOperations BinaryArithmetic
namespace WordList.Lookup

def step (x : List Bool) : List Bool :=
  if value (extractPrefix x)=0 then x
  else pairBits ((value (extractPrefix x)-1).bits,WordList.tail (discardPrefix x))
noncomputable def step_computes : PolyComputes step := by
  have hd := NatOps.sub extractPrefix_computes (const_computes [true])
  have hp := hd.pair (discardPrefix_computes.comp WordList.tail_computes)
  have hh := (NatOps.zero extractPrefix_computes).cond id_computes hp
  unfold step
  simpa [value,Function.comp_def] using hh
lemma decrement_length (x : List Bool) : (value x-1).bits.length ≤ x.length := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le_size (Nat.sub_le _ _) |>.trans
  simpa only [normalize_eq_bits,Nat.size_eq_bits_len] using BinaryDivision.normalize_length x
lemma first_step (x : List Bool) : (extractPrefix (step x)).length ≤ (extractPrefix x).length := by
  unfold step; split_ifs
  · exact le_rfl
  · rw [extractPrefix_pairBits]; exact decrement_length _
lemma rest_step (x : List Bool) : (discardPrefix (step x)).length ≤ (discardPrefix x).length := by
  unfold step; split_ifs
  · exact le_rfl
  · rw [discardPrefix_pairBits]; exact (WordList.tail_length _).trans (Nat.sub_le _ _)
lemma length_step (x : List Bool) : (step x).length ≤ max x.length
    (2*(extractPrefix x).length+1+(discardPrefix x).length) := by
  unfold step; split_ifs
  · exact Nat.le_max_left _ _
  · rw [pairBits_length]
    dsimp only
    have hi := decrement_length (extractPrefix x)
    have hl := WordList.tail_length (discardPrefix x)
    omega
lemma iterate_bounds (x : List Bool) (n : ℕ) :
    (extractPrefix (step^[n] x)).length ≤ (extractPrefix x).length ∧
    (discardPrefix (step^[n] x)).length ≤ (discardPrefix x).length ∧
    (step^[n] x).length ≤ max x.length (2*(extractPrefix x).length+1+(discardPrefix x).length) := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl,Nat.le_max_left _ _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hf := first_step (step^[n] x)
    have hr := rest_step (step^[n] x)
    have hl := length_step (step^[n] x)
    exact ⟨hf.trans ih.1,hr.trans ih.2.1,by omega⟩

def run (x : List Bool) : List Bool := WordList.head (discardPrefix (step^[x.length] x))
noncomputable def run_computes : PolyComputes run := by
  have hi := BoundedIteration.polynomialRun_computes step_computes Polynomial.X (4*Polynomial.X+1)
  have hh := (hi.comp discardPrefix_computes).comp WordList.head_computes
  have he (x : List Bool) : BoundedIteration.polynomialRun step Polynomial.X (4*Polynomial.X+1) x=
      step^[x.length] x := by
    have ht := BoundedIteration.polynomialRun_eq step Polynomial.X (4*Polynomial.X+1) x (by
      intro j _
      have hb := (iterate_bounds x j).2.2
      obtain ⟨hf,hr⟩ := ProductBits.projections_length x
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
        Polynomial.eval_one]
      omega)
    simpa only [Polynomial.eval_X] using ht
  change PolyComputes (fun x=>WordList.head (discardPrefix (step^[x.length] x)))
  simpa only [Function.comp_def,he] using hh
lemma step_zero (ws : List (List Bool)) :
    step (pairBits (Nat.bits 0,encode ws))=pairBits (Nat.bits 0,encode ws) := by
  simp only [step,extractPrefix_pairBits,value_bits,ite_true]
lemma step_succ (i : ℕ) (ws : List (List Bool)) :
    step (pairBits ((i+1).bits,encode ws))=pairBits (i.bits,encode ws.tail) := by
  simp only [step,extractPrefix_pairBits,value_bits,Nat.add_eq_zero_iff,Nat.one_ne_zero,
    and_false,ite_false,Nat.add_sub_cancel,discardPrefix_pairBits]
  cases ws with
  | nil => rfl
  | cons w ws => simp only [encode,tail_cons,List.tail_cons]
lemma head_iterate (n i : ℕ) (ws : List (List Bool)) (hn : ws.length ≤ n) :
    WordList.head (discardPrefix (step^[n] (pairBits (i.bits,encode ws))))=ws[i]?.getD [] := by
  induction n generalizing i ws with
  | zero =>
    have hw : ws=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst ws
    simp only [Function.iterate_zero_apply,discardPrefix_pairBits,encode,List.getElem?_nil,Option.getD_none]
    rfl
  | succ n ih =>
    cases i with
    | zero =>
      rw [Function.iterate_fixed (step_zero ws)]
      rw [discardPrefix_pairBits]
      cases ws with
      | nil => rfl
      | cons w ws => simp only [encode,head_cons,List.getElem?_cons_zero,Option.getD_some]
    | succ i =>
      rw [Function.iterate_succ_apply,step_succ]
      have hl : ws.tail.length ≤ n := by simp only [List.length_tail]; omega
      rw [ih i ws.tail hl]
      cases ws <;> rfl
lemma run_encode (i : ℕ) (ws : List (List Bool)) :
    run (pairBits (i.bits,encode ws))=ws[i]?.getD [] := by
  apply head_iterate
  have h := length_le_encode ws
  rw [pairBits_length]
  dsimp only
  omega
end WordList.Lookup
end
open WordOperations
namespace WordList
lemma length_encode_append (xs ys : List (List Bool)) :
    (encode (xs++ys)).length=(encode xs).length+(encode ys).length := by
  induction xs with
  | nil => simp only [List.nil_append,encode,List.length_nil,Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append,encode,length_cons,ih]; omega
lemma length_encode_drop (xs : List (List Bool)) (n : ℕ) :
    (encode (xs.drop n)).length ≤ (encode xs).length := by
  have h := length_encode_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop] at h
  omega
namespace Fold

def pack (ws ctx a : List Bool) : List Bool := pairBits (ws,pairBits (ctx,a))
def items (x : List Bool) := extractPrefix x
def context (x : List Bool) := extractPrefix (discardPrefix x)
def accum (x : List Bool) := discardPrefix (discardPrefix x)
@[simp] lemma items_pack (ws ctx a : List Bool) : items (pack ws ctx a)=ws := by
  simp only [items,pack,extractPrefix_pairBits]
@[simp] lemma context_pack (ws ctx a : List Bool) : context (pack ws ctx a)=ctx := by
  simp only [context,pack,extractPrefix_pairBits,discardPrefix_pairBits]
@[simp] lemma accum_pack (ws ctx a : List Bool) : accum (pack ws ctx a)=a := by
  simp only [accum,pack,discardPrefix_pairBits]
lemma length_pack (ws ctx a : List Bool) : (pack ws ctx a).length=2*ws.length+2*ctx.length+a.length+2 := by
  simp only [pack,pairBits_length]; omega
noncomputable def items_computes : PolyComputes items := extractPrefix_computes
noncomputable def context_computes : PolyComputes context := discardPrefix_computes.comp extractPrefix_computes
noncomputable def accum_computes : PolyComputes accum := discardPrefix_computes.comp discardPrefix_computes
noncomputable def pack_computes {w c a : List Bool → List Bool} (hw : PolyComputes w)
    (hc : PolyComputes c) (ha : PolyComputes a) : PolyComputes (fun x=>pack (w x) (c x) (a x)) :=
  hw.pair (hc.pair ha)

def step (f : List Bool → List Bool) (x : List Bool) : List Bool :=
  if items x=[] then x else pack (WordList.tail (items x)) (context x)
    (f (pairBits (context x,pairBits (WordList.head (items x),accum x))))
noncomputable def step_computes {f : List Bool → List Bool} (hf : PolyComputes f) : PolyComputes (step f) := by
  have ha := (context_computes.pair ((items_computes.comp head_computes).pair accum_computes)).comp hf
  have ht := pack_computes (items_computes.comp tail_computes) context_computes ha
  have hh := (items_computes.comp isEmpty_computes).cond id_computes ht
  unfold step
  simpa only [Function.comp_def,decide_eq_true_eq,id_eq] using hh

def operation (f : List Bool → List Bool) (ctx : List Bool) (a w : List Bool) : List Bool :=
  f (pairBits (ctx,pairBits (w,a)))
lemma step_nil (f : List Bool → List Bool) (ctx a : List Bool) :
    step f (pack (encode []) ctx a)=pack (encode []) ctx a := by
  simp only [step,items_pack,encode,ite_true]
lemma step_cons (f : List Bool → List Bool) (ctx a w : List Bool) (ws : List (List Bool)) :
    step f (pack (encode (w::ws)) ctx a)=pack (encode ws) ctx (operation f ctx a w) := by
  simp only [step,items_pack,encode,cons_ne_nil,ite_false,context_pack,head_cons,tail_cons,accum_pack,operation]
lemma iterate_pack (f : List Bool → List Bool) (ctx a : List Bool) (ws : List (List Bool)) (n : ℕ) :
    (step f)^[n] (pack (encode ws) ctx a)=
      pack (encode (ws.drop n)) ctx ((ws.take n).foldl (operation f ctx) a) := by
  induction n generalizing ws a with
  | zero => simp only [Function.iterate_zero_apply,List.drop_zero,List.take_zero,List.foldl_nil]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases ws with
    | nil =>
      rw [step_nil,Function.iterate_fixed (step_nil f ctx a)]
      rfl
    | cons w ws =>
      rw [step_cons,ih]
      simp only [List.drop_succ_cons,List.take_succ_cons,List.foldl_cons]

noncomputable def run (f : List Bool → List Bool) (R : Polynomial ℕ) : List Bool → List Bool :=
  accum ∘ BoundedIteration.polynomialRun (step f) Polynomial.X R
noncomputable def run_computes {f : List Bool → List Bool} (hf : PolyComputes f) (R : Polynomial ℕ) :
    PolyComputes (run f R) :=
  (BoundedIteration.polynomialRun_computes (step_computes hf) Polynomial.X R).comp accum_computes

lemma run_encode (f : List Bool → List Bool) (R : Polynomial ℕ) (ctx a : List Bool)
    (ws : List (List Bool)) (B : ℕ)
    (hB : ∀ n,((ws.take n).foldl (operation f ctx) a).length ≤ B)
    (hR : 2*(encode ws).length+2*ctx.length+B+2 ≤ R.eval (pack (encode ws) ctx a).length) :
    run f R (pack (encode ws) ctx a)=ws.foldl (operation f ctx) a := by
  have he := BoundedIteration.polynomialRun_eq (step f) Polynomial.X R (pack (encode ws) ctx a) (by
    intro j _
    rw [iterate_pack,length_pack]
    have hd := length_encode_drop ws j
    have hb := hB j
    omega)
  simp only [run,Function.comp_apply,he,Polynomial.eval_X,iterate_pack,accum_pack]
  rw [List.take_of_length_le]
  have hw := length_le_encode ws
  rw [length_pack]
  omega
end Fold
end WordList
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace Signed
lemma encode_length (z : ℤ) : (encode z).length=z.natAbs.size+1 := by
  simp only [encode,List.length_cons,Nat.size_eq_bits_len]
lemma natSize_add (a b : ℕ) : (a+b).size ≤ a.size+b.size+1 := by
  apply Nat.size_le.mpr
  have ha : a<2^(a.size+b.size) := (Nat.lt_size_self a).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hb : b<2^(a.size+b.size) := (Nat.lt_size_self b).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  calc
    a+b < 2^(a.size+b.size)+2^(a.size+b.size) := Nat.add_lt_add ha hb
    _ = 2^(a.size+b.size+1) := by rw [pow_succ]; omega
lemma encode_add_length (a b : ℤ) :
    (encode (a+b)).length ≤ (encode a).length+(encode b).length := by
  simp only [encode_length]
  have h := (Nat.size_le_size (Int.natAbs_add_le a b)).trans (natSize_add a.natAbs b.natAbs)
  omega
lemma encode_sum_length (xs : List ℤ) :
    (encode xs.sum).length ≤ 1+((xs.map encode).map List.length).sum := by
  induction xs with
  | nil => simp [encode_length]
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons]
    have h := encode_add_length x xs.sum
    omega
end Signed
namespace WordList
lemma length_encode_take (xs : List (List Bool)) (n : ℕ) :
    (encode (xs.take n)).length ≤ (encode xs).length := by
  have h := length_encode_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop] at h
  omega
end WordList
namespace IntegerArray

def encode (xs : List ℤ) : List Bool := WordList.encode (xs.map Signed.encode)
def addOp (x : List Bool) : List Bool := Signed.encode
  (Signed.decode (extractPrefix (discardPrefix x))+Signed.decode (discardPrefix (discardPrefix x)))
noncomputable def addOp_computes : PolyComputes addOp := discardPrefix_computes.comp Signed.add_computes
lemma fold_add (xs : List ℤ) (a : ℤ) (ctx : List Bool) :
    (xs.map Signed.encode).foldl (WordList.Fold.operation addOp ctx) (Signed.encode a)=
      Signed.encode (a+xs.sum) := by
  induction xs generalizing a with
  | nil => simp only [List.map_nil,List.foldl_nil,List.sum_nil,add_zero]
  | cons x xs ih =>
    simp only [List.map_cons,List.foldl_cons,WordList.Fold.operation,addOp,
      extractPrefix_pairBits,discardPrefix_pairBits,Signed.encode_decode,ih,List.sum_cons]
    congr 1
    ring

noncomputable def sumWords (x : List Bool) : List Bool :=
  WordList.Fold.run addOp (4*Polynomial.X+4) (WordList.Fold.pack x [] (Signed.encode 0))
noncomputable def sumWords_computes : PolyComputes sumWords :=
  (WordList.Fold.pack_computes id_computes (const_computes []) (const_computes (Signed.encode 0))).comp
    (WordList.Fold.run_computes addOp_computes (4*Polynomial.X+4))
lemma sumWords_encode (xs : List ℤ) : sumWords (encode xs)=Signed.encode xs.sum := by
  unfold sumWords encode
  rw [WordList.Fold.run_encode addOp (4*Polynomial.X+4) [] (Signed.encode 0)
    (xs.map Signed.encode) (1+(WordList.encode (xs.map Signed.encode)).length)]
  · simpa only [zero_add] using fold_add xs 0 []
  · intro n
    rw [←List.map_take,fold_add,zero_add]
    have hs := Signed.encode_sum_length (xs.take n)
    have hl := WordList.length_encode (xs.take n |>.map Signed.encode)
    have ht := WordList.length_encode_take (xs.map Signed.encode) n
    rw [←List.map_take] at ht
    omega
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      WordList.Fold.length_pack,List.length_nil,Nat.mul_zero,Nat.add_zero]
    omega
noncomputable def sum : Turing.TapePoly encode Signed.encode List.sum :=
  sumWords_computes.reencode _ _ sumWords_encode

def encodePairs (xs : List (ℤ×ℤ)) : List Bool :=
  WordList.encode (xs.map (fun p=>pairBits (Signed.encode p.1,Signed.encode p.2)))
def mulOp (x : List Bool) : List Bool := Signed.encode
  (Signed.decode (extractPrefix (discardPrefix x))*Signed.decode (discardPrefix (discardPrefix x)))
noncomputable def mulOp_computes : PolyComputes mulOp := discardPrefix_computes.comp Signed.mul_computes

noncomputable def dotWords : List Bool → List Bool :=
  sumWords ∘ ((WordList.mapWith mulOp) ∘ (fun x=>pairBits ([],x)))
noncomputable def mappedProducts_computes : PolyComputes (WordList.mapWith mulOp) :=
  WordList.mapWith_computes (f:=mulOp) mulOp_computes
noncomputable def prefixEmpty_computes : PolyComputes (fun x=>pairBits ([],x)) :=
  PolyComputes.pair (f:=fun _=>[]) (g:=id) (const_computes []) id_computes
noncomputable def productsWords_computes :
    PolyComputes ((WordList.mapWith mulOp) ∘ (fun x=>pairBits ([],x))) :=
  PolyComputes.comp (f:=fun x=>pairBits ([],x)) (g:=WordList.mapWith mulOp)
    prefixEmpty_computes mappedProducts_computes
noncomputable def dotWords_computes : PolyComputes dotWords :=
  PolyComputes.comp (f:=((WordList.mapWith mulOp) ∘ (fun x=>pairBits ([],x))))
    (g:=sumWords) productsWords_computes sumWords_computes
lemma dotWords_encode (xs : List (ℤ×ℤ)) :
    dotWords (encodePairs xs)=Signed.encode (xs.map (fun p=>p.1*p.2)).sum := by
  simp only [dotWords,Function.comp_apply,encodePairs,WordList.mapWith_encode,List.map_map,Function.comp_def,mulOp,
    discardPrefix_pairBits,extractPrefix_pairBits,Signed.encode_decode]
  simpa only [encode,List.map_map,Function.comp_def] using sumWords_encode (xs.map (fun p=>p.1*p.2))
noncomputable def dot : Turing.TapePoly encodePairs Signed.encode
    (fun xs=>(xs.map (fun p=>p.1*p.2)).sum) :=
  dotWords_computes.reencode _ _ dotWords_encode
end IntegerArray
end MetricKMedianRecovery.BitMachine

end OAI


namespace OAI

namespace MetricKMedianRecovery.BitMachine

section
open WordOperations
namespace WordList
lemma length_encode_reverse (xs : List (List Bool)) : (encode xs.reverse).length=(encode xs).length := by
  simp only [length_encode,List.map_reverse,List.sum_reverse,List.length_reverse]
lemma length_encode_zip (xs ys : List (List Bool)) :
    (encode ((xs.zip ys).map pairBits)).length ≤ 2*(encode xs).length+(encode ys).length := by
  induction xs generalizing ys with
  | nil => simp only [List.zip_nil_left,List.map_nil,encode,List.length_nil,Nat.zero_le]
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.zip_nil_right,List.map_nil,encode,List.length_nil,Nat.zero_le]
    | cons y ys =>
      simp only [List.zip_cons_cons,List.map_cons,encode,length_cons,pairBits_length]
      have h := ih ys
      omega
namespace Zip

def op (x : List Bool) : List Bool :=
  let a := discardPrefix (discardPrefix x)
  let ys := extractPrefix a
  let os := discardPrefix a
  if ys=[] then a else pairBits (WordList.tail ys,cons (pairBits (extractPrefix (discardPrefix x),head ys)) os)
noncomputable def op_computes : PolyComputes op := by
  let a : PolyComputes (fun x=>discardPrefix (discardPrefix x)) := discardPrefix_computes.comp discardPrefix_computes
  let ys : PolyComputes (fun x=>extractPrefix (discardPrefix (discardPrefix x))) := a.comp extractPrefix_computes
  let os : PolyComputes (fun x=>discardPrefix (discardPrefix (discardPrefix x))) := a.comp discardPrefix_computes
  have hh := ys.comp isEmpty_computes
  have hv := (discardPrefix_computes.comp extractPrefix_computes).pair (ys.comp head_computes)
  have ht := (ys.comp tail_computes).pair (cons_computes hv os)
  unfold op
  simpa only [Function.comp_def,decide_eq_true_eq] using hh.cond a ht
lemma op_nil (w : List Bool) (os : List (List Bool)) :
    Fold.operation op [] (pairBits (encode [],encode os)) w=pairBits (encode [],encode os) := by
  simp only [Fold.operation,op,extractPrefix_pairBits,discardPrefix_pairBits,encode,ite_true]
lemma op_cons (w y : List Bool) (ys os : List (List Bool)) :
    Fold.operation op [] (pairBits (encode (y::ys),encode os)) w=
      pairBits (encode ys,encode (pairBits (w,y)::os)) := by
  simp only [Fold.operation,op,extractPrefix_pairBits,discardPrefix_pairBits,encode,cons_ne_nil,ite_false,
    tail_cons,head_cons]
lemma fold_eq (xs ys os : List (List Bool)) :
    xs.foldl (Fold.operation op []) (pairBits (encode ys,encode os))=
      pairBits (encode (ys.drop xs.length),encode (((xs.zip ys).map pairBits).reverse++os)) := by
  induction xs generalizing ys os with
  | nil => simp only [List.foldl_nil,List.length_nil,List.drop_zero,List.zip_nil_left,List.map_nil,
      List.reverse_nil,List.nil_append]
  | cons x xs ih =>
    rw [List.foldl_cons]
    cases ys with
    | nil =>
      rw [op_nil,ih]
      simp only [List.drop_nil,List.zip_nil_right,List.map_nil,List.reverse_nil,List.nil_append]
    | cons y ys =>
      rw [op_cons,ih]
      simp only [List.length_cons,List.drop_succ_cons,List.zip_cons_cons,List.map_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append]

noncomputable def run (x : List Bool) : List Bool := reverse (discardPrefix
  (Fold.run op (4*Polynomial.X+4) (Fold.pack (extractPrefix x) [] (pairBits (discardPrefix x,[])))))
noncomputable def run_computes : PolyComputes run := by
  have ha : PolyComputes (fun x=>pairBits (discardPrefix x,[])) := discardPrefix_computes.pair (const_computes [])
  have hi := Fold.pack_computes extractPrefix_computes (const_computes []) ha
  have hf := hi.comp (Fold.run_computes op_computes (4*Polynomial.X+4))
  exact (hf.comp discardPrefix_computes).comp reverse_computes
lemma run_encode (xs ys : List (List Bool)) :
    run (pairBits (encode xs,encode ys))=encode ((xs.zip ys).map pairBits) := by
  unfold run
  rw [extractPrefix_pairBits,discardPrefix_pairBits]
  change reverse (discardPrefix (Fold.run op _ (Fold.pack (encode xs) [] (pairBits (encode ys,encode [])))))=_
  rw [Fold.run_encode op (4*Polynomial.X+4) [] (pairBits (encode ys,encode [])) xs
    (2*(encode xs).length+3*(encode ys).length+1)]
  · rw [fold_eq,discardPrefix_pairBits,List.append_nil,reverse_encode,List.reverse_reverse]
  · intro n
    rw [fold_eq,List.append_nil,pairBits_length]
    dsimp only
    have hd := length_encode_drop ys (xs.take n).length
    have hz := length_encode_zip (xs.take n) ys
    have ht := length_encode_take xs n
    rw [length_encode_reverse]
    omega
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      Fold.length_pack,List.length_nil,Nat.mul_zero,Nat.add_zero,pairBits_length,encode]
    omega
end Zip
end WordList
namespace IntegerArray
noncomputable def dotListsWords : List Bool → List Bool := dotWords ∘ WordList.Zip.run
noncomputable def dotListsWords_computes : PolyComputes dotListsWords := WordList.Zip.run_computes.comp dotWords_computes
lemma dotListsWords_encode (xs ys : List ℤ) :
    dotListsWords (pairBits (encode xs,encode ys))=Signed.encode ((xs.zip ys).map (fun p=>p.1*p.2)).sum := by
  simp only [dotListsWords,Function.comp_apply,encode,WordList.Zip.run_encode,List.zip_map,List.map_map,Function.comp_def]
  exact dotWords_encode _
noncomputable def dotLists : Turing.TapePoly
    (fun p : List ℤ×List ℤ=>pairBits (encode p.1,encode p.2)) Signed.encode
    (fun p=>((p.1.zip p.2).map (fun q=>q.1*q.2)).sum) :=
  dotListsWords_computes.reencode _ _ (fun p=>dotListsWords_encode p.1 p.2)
end IntegerArray
end
open WordOperations BinaryArithmetic
namespace WordList
lemma encode_le_bound (ws : List (List Bool)) (B : ℕ) (hB : ∀ w∈ws,w.length ≤ B) :
    (encode ws).length ≤ ws.length*(2*B+2) := by
  induction ws with
  | nil => simp only [encode,List.length_nil,Nat.zero_mul,Nat.le_refl]
  | cons w ws ih =>
    have hw := hB w (List.mem_cons_self ..)
    have ht := ih (fun x hx=>hB x (List.mem_cons_of_mem _ hx))
    simp only [encode,length_cons,List.length_cons]
    nlinarith
namespace Indices

def op (x : List Bool) : List Bool :=
  let a := discardPrefix (discardPrefix x)
  pairBits ((value (extractPrefix a)+1).bits,cons (extractPrefix a) (discardPrefix a))
noncomputable def op_computes : PolyComputes op := by
  let a : PolyComputes (fun x=>discardPrefix (discardPrefix x)) := discardPrefix_computes.comp discardPrefix_computes
  let l := a.comp extractPrefix_computes
  let r := a.comp discardPrefix_computes
  have hi := NatOps.add l (const_computes [true])
  have hh := hi.pair (cons_computes l r)
  unfold op
  simpa only [Function.comp_def,value,Bool.toNat_true,Nat.mul_zero,Nat.add_zero] using hh
lemma op_pair (w : List Bool) (a : ℕ) (os : List (List Bool)) :
    Fold.operation op [] (pairBits (a.bits,encode os)) w=
      pairBits ((a+1).bits,encode (a.bits::os)) := by
  simp only [Fold.operation,op,discardPrefix_pairBits,extractPrefix_pairBits,value_bits,encode]
lemma fold_eq (ws os : List (List Bool)) (a : ℕ) :
    ws.foldl (Fold.operation op []) (pairBits (a.bits,encode os))=
      pairBits ((a+ws.length).bits,encode ((List.range' a ws.length |>.map Nat.bits).reverse++os)) := by
  induction ws generalizing a os with
  | nil => simp only [List.foldl_nil,List.length_nil,Nat.add_zero,List.range'_zero,List.map_nil,
      List.reverse_nil,List.nil_append]
  | cons w ws ih =>
    rw [List.foldl_cons,op_pair,ih]
    simp only [List.length_cons,List.range'_succ,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,Nat.add_assoc,Nat.add_comm 1]
lemma bits_length_le (n : ℕ) : n.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self
lemma range_length (n : ℕ) : (encode ((List.range' 0 n).map Nat.bits)).length ≤ n*(2*n+2) := by
  have hh := encode_le_bound ((List.range' 0 n).map Nat.bits) n (by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    have hh := (List.mem_range'_1.mp hi).2
    exact (bits_length_le i).trans (by omega))
  simpa only [List.length_map,List.length_range'] using hh

noncomputable def run (x : List Bool) : List Bool := reverse (discardPrefix
  (Fold.run op (20*(Polynomial.X+1)^2) (Fold.pack x [] (pairBits (Nat.bits 0,encode [])))))
noncomputable def run_computes : PolyComputes run := by
  have hi := Fold.pack_computes id_computes (const_computes [])
    (const_computes (pairBits (Nat.bits 0,encode [])))
  have hf := hi.comp (Fold.run_computes op_computes (20*(Polynomial.X+1)^2))
  exact (hf.comp discardPrefix_computes).comp reverse_computes
lemma run_encode (ws : List (List Bool)) : run (encode ws)=encode ((List.range ws.length).map Nat.bits) := by
  unfold run
  rw [Fold.run_encode op (20*(Polynomial.X+1)^2) [] (pairBits (Nat.bits 0,encode [])) ws
    (2*ws.length+1+ws.length*(2*ws.length+2))]
  · rw [fold_eq,discardPrefix_pairBits,List.append_nil,reverse_encode,List.reverse_reverse,List.range_eq_range']
  · intro n
    rw [fold_eq,Nat.zero_add,List.append_nil,pairBits_length]
    dsimp only
    rw [length_encode_reverse]
    have hb := bits_length_le (ws.take n).length
    have hr := range_length (ws.take n).length
    have hl : (ws.take n).length ≤ ws.length := by simp only [List.length_take]; omega
    nlinarith
  · simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,Fold.length_pack,List.length_nil,Nat.mul_zero,Nat.add_zero]
    have hw := length_le_encode ws
    have hsq := Nat.mul_le_mul hw hw
    nlinarith [Nat.zero_le ((pairBits (Nat.bits 0, encode [])).length)]
end Indices
end WordList
end MetricKMedianRecovery.BitMachine

end OAI
