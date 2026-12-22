import Polylog.TapeMul

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Source selection from
the previous Astra upper bound. Combined files and narrowed imports
for Lean 4.37 and Mathlib's TM2ComputableInPolyTime. -/

-- Source Recovery/LeftNum.lean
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

noncomputable def addition : Turing.TM2ComputableInPolyTime
    (fun p : ℚ×ℚ=>pairBits (encode p.1,encode p.2)) encode (fun p=>p.1+p.2) :=
  addWords_computes.reencode _ _ (fun p=>addWords_pair p.1 p.2)
noncomputable def multiplication : Turing.TM2ComputableInPolyTime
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
noncomputable def lessEqual : Turing.TM2ComputableInPolyTime
    (fun p : ℚ×ℚ=>pairBits (encode p.1,encode p.2)) (fun b:Bool=>[b]) (fun p=>decide (p.1≤p.2)) :=
  leWords_computes.reencode _ _ (fun p=>leWords_pair p.1 p.2)

def negWords (x : List Bool) : List Bool :=
  pairBits (Signed.encode (-Signed.decode (numerator x)),denominator x)
noncomputable def negWords_computes : PolyComputes negWords :=
  (Signed.neg numerator_computes).pair denominator_computes
lemma negWords_encode (x : ℚ) : negWords (encode x)=encode (-x) := by
  simp only [negWords,numerator_encode,denominator_encode,Signed.encode_decode]
  simp only [encode,Rat.neg_num,Rat.neg_den]
noncomputable def negation : Turing.TM2ComputableInPolyTime encode encode (fun x:ℚ=>-x) :=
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
    exact congrArg encode (by simpa only [Rat.num_inv,Rat.den_inv,hz,ite_false] using Rat.mkRat_self x⁻¹)
noncomputable def inverse : Turing.TM2ComputableInPolyTime encode encode (fun x:ℚ=>x⁻¹) :=
  invWords_computes.reencode _ _ invWords_encode

end BinaryRational
end MetricKMedianRecovery.BitMachine

end OAI

-- Source Recovery/Pack3.lean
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
    · rw [ite_eq_left hc]
      simp only [mass,counter_pack,data_pack,output_pack,List.length_nil]
      omega
    · rw [ite_eq_right hc]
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
    · rw [ite_eq_left hc]
      simp only [rank,head_pack,Option.some.injEq,Bool.false_eq_true,ite_false,Nat.zero_le]
    · rw [ite_eq_right hc]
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
  rw [ite_eq_left hp] at hh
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

-- Source Recovery/Step.lean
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
    · rw [ite_eq_left hc]
      simp only [rank,head_pack,Option.some.injEq,Bool.false_eq_true,ite_false,Nat.zero_le]
    · rw [ite_eq_right hc]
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
  rw [ite_eq_left hp] at hh; omega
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
