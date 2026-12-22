import Polylog.TapeIter

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Source selection from
the previous Astra upper bound. Combined files and narrowed imports
for Lean 4.37 and Mathlib's TM2ComputableInPolyTime. -/

-- Source Machines/Program2.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open Turing Turing.TM2 StateTransition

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
  rfl

lemma stop (x : List Bool) (h : x.head? ≠ some true) :
    (program p).machine.step (controlCfg p x) = some (haltList (program p).machine x) := by
  rw [haltList_bool]
  simp only [FinTM2.step,controlCfg,program,TM2.step,TM2.stepAux,Function.update_self,h,
    decide_false,Bool.cond_false]
  rfl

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
    (next f)^[n] x = x := Function.iterate_fixed (show next f x = x from ite_eq_right h) n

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
    · have hnext : next f x = f x := ite_eq_left hx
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

-- Source Recovery/Pack.lean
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
  simpa only [BinaryArithmetic.normalize,List.length_reverse] using (List.dropWhile_sublist (l := x.reverse) (fun b:Bool=>!b)).length_le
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
  rw [ite_eq_left hp] at hh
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

-- Source Recovery/DigitBit.lean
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
  rfl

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
  · simp only [divide,er,ep,hy,ite_true,Nat.div_zero,show Nat.bits 0=[] from rfl,Nat.mod_zero,normalize_eq_bits]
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

noncomputable def division : TM2ComputableInPolyTime
    (fun p : ℕ×ℕ=>pairBits (p.1.bits,p.2.bits))
    (fun p : ℕ×ℕ=>pairBits (p.1.bits,p.2.bits)) (fun p=>(p.1/p.2,p.1%p.2)) :=
  divide_computes.reencode _ _ (fun p=>by simpa only [value_bits] using divide_pair p.1.bits p.2.bits)

end BinaryDivision
end MetricKMedianRecovery.BitMachine

end OAI

-- Source Recovery/Pack2.lean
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
    rw [ite_eq_left hx]
    exact ⟨hh.1,by simpa using hh.2.1,hh.2.2.trans (Nat.le_max_right _ _)⟩
  · have hr : rank x=0 := ite_eq_right hx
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
  rw [ite_eq_left h] at hh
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

noncomputable def gcd : TM2ComputableInPolyTime
    (fun p : ℕ×ℕ=>pairBits (p.1.bits,p.2.bits)) Nat.bits (fun p=>Nat.gcd p.1 p.2) :=
  gcdWords_computes.reencode _ _ (fun p=>by simpa only [value_bits] using gcdWords_pair p.1.bits p.2.bits)

end BinaryGCD
end MetricKMedianRecovery.BitMachine

end OAI
