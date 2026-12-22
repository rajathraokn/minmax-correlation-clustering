import Polylog.TapeRat

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Source selection from
the previous Astra upper bound. Combined files and narrowed imports
for Lean 4.37 and Mathlib's TM2ComputableInPolyTime. -/

-- Source Recovery/Copies.lean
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
    · rw [ite_eq_left hc]
      simp only [rank,head_pack,Option.some.injEq,Bool.false_eq_true,ite_false,Nat.zero_le]
    · rw [ite_eq_right hc]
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
  rw [ite_eq_left hp] at hh; omega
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

-- Source Recovery/LengthPolynomial.lean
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
    · rw [ite_eq_left hc]
      simp only [rank,head_pack,Option.some.injEq,Bool.false_eq_true,ite_false,Nat.zero_le]
    · rw [ite_eq_right hc]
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
  rw [ite_eq_left hp] at hh; omega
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

-- Source Recovery/Step2.lean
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
