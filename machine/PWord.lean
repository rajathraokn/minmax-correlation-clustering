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
import PArith
namespace OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace BinaryRational
lemma encode_length (q : ℚ) : (encode q).length=2*(q.num.natAbs.size+1)+1+q.den.size := by
  simp only [encode,pairBits_length,Signed.encode_length,←Nat.size_eq_bits_len]

end BinaryRational
namespace RationalArray
def encode (xs : List ℚ) : List Bool := WordList.encode (xs.map BinaryRational.encode)

end RationalArray
namespace BinaryRational
def castIntWords (x : List Bool) : List Bool := pairBits (x,Nat.bits 1)
noncomputable def castIntWords_computes : PolyComputes castIntWords := id_computes.pair (const_computes (Nat.bits 1))
lemma castIntWords_encode (z : ℤ) : castIntWords (Signed.encode z)=encode (z:ℚ) := by
  simp only [castIntWords,encode,Rat.num_intCast,Rat.den_intCast]
def subInput (x : List Bool) : List Bool := pairBits (extractPrefix x,negWords (discardPrefix x))
noncomputable def subInput_computes : PolyComputes subInput :=
  extractPrefix_computes.pair (discardPrefix_computes.comp negWords_computes)
def subWords : List Bool → List Bool := addWords ∘ subInput
noncomputable def subWords_computes : PolyComputes subWords := subInput_computes.comp addWords_computes
lemma subWords_pair (a b : ℚ) : subWords (pairBits (encode a,encode b))=encode (a-b) := by
  simp only [subWords,Function.comp_apply,subInput,extractPrefix_pairBits,discardPrefix_pairBits,
    negWords_encode,addWords_pair,sub_eq_add_neg]
def secondInverse : List Bool → List Bool := invWords ∘ discardPrefix
noncomputable def secondInverse_computes : PolyComputes secondInverse :=
  PolyComputes.comp (f:=discardPrefix) (g:=invWords) discardPrefix_computes invWords_computes
def divInput (x : List Bool) : List Bool := pairBits (extractPrefix x,secondInverse x)
noncomputable def divInput_computes : PolyComputes divInput :=
  extractPrefix_computes.pair secondInverse_computes
def divWords : List Bool → List Bool := mulWords ∘ divInput
noncomputable def divWords_computes : PolyComputes divWords := divInput_computes.comp mulWords_computes
lemma divWords_pair (a b : ℚ) : divWords (pairBits (encode a,encode b))=encode (a/b) := by
  simp only [divWords,Function.comp_apply,divInput,secondInverse,extractPrefix_pairBits,discardPrefix_pairBits,
    invWords_encode,mulWords_pair,div_eq_mul_inv]
def natWords (x : List Bool) : List Bool := castIntWords (Signed.encode (value x:ℤ))
noncomputable def natWords_computes : PolyComputes natWords :=
  (Signed.cast_computes id_computes).comp castIntWords_computes
lemma natWords_bits (n : ℕ) : natWords n.bits=encode (n:ℚ) := by
  simp only [natWords,value_bits,castIntWords_encode,Int.cast_natCast]
end BinaryRational
namespace RatOps
open BinaryRational
noncomputable def ofWords {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x=>encode (decode (f x))) := by
  have hh := hf.comp BinaryRational.normalize_computes
  simpa only [Function.comp_def] using hh
noncomputable def nat {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x=>encode (value (f x):ℚ)) := by
  have hh := hf.comp BinaryRational.natWords_computes
  simpa only [Function.comp_def,BinaryRational.natWords,BinaryRational.castIntWords_encode,Int.cast_natCast] using hh
noncomputable def const (r : ℚ) : PolyComputes (fun _ : List Bool=>encode r) := const_computes (encode r)
noncomputable def add {f g : List Bool → ℚ}
    (hf : PolyComputes (fun x=>encode (f x))) (hg : PolyComputes (fun x=>encode (g x))) :
    PolyComputes (fun x=>encode (f x+g x)) := by
  have hh := (hf.pair hg).comp addWords_computes
  simpa only [Function.comp_def,addWords_pair] using hh
noncomputable def mul {f g : List Bool → ℚ}
    (hf : PolyComputes (fun x=>encode (f x))) (hg : PolyComputes (fun x=>encode (g x))) :
    PolyComputes (fun x=>encode (f x*g x)) := by
  have hh := (hf.pair hg).comp mulWords_computes
  simpa only [Function.comp_def,mulWords_pair] using hh
noncomputable def sub {f g : List Bool → ℚ}
    (hf : PolyComputes (fun x=>encode (f x))) (hg : PolyComputes (fun x=>encode (g x))) :
    PolyComputes (fun x=>encode (f x-g x)) := by
  have hh := (hf.pair hg).comp subWords_computes
  simpa only [Function.comp_def,subWords_pair] using hh
noncomputable def div {f g : List Bool → ℚ}
    (hf : PolyComputes (fun x=>encode (f x))) (hg : PolyComputes (fun x=>encode (g x))) :
    PolyComputes (fun x=>encode (f x/g x)) := by
  have hh := (hf.pair hg).comp divWords_computes
  simpa only [Function.comp_def,divWords_pair] using hh

end RatOps
namespace RatOps
noncomputable def le {f g : List Bool → ℚ}
    (hf : PolyComputes (fun x=>BinaryRational.encode (f x)))
    (hg : PolyComputes (fun x=>BinaryRational.encode (g x))) :
    PolyComputes (fun x=>[decide (f x≤g x)]) := by
  have hh := (hf.pair hg).comp BinaryRational.leWords_computes
  simpa only [Function.comp_def,BinaryRational.leWords_pair] using hh
end RatOps
namespace WordList
lemma length_member_le_encode {ws : List (List Bool)} {w : List Bool} (hw : w∈ws) :
    w.length≤(encode ws).length := by
  induction ws with
  | nil => simp only [List.not_mem_nil] at hw
  | cons v vs ih =>
    simp only [List.mem_cons] at hw
    rw [encode,length_cons]
    rcases hw with rfl|hv
    · omega
    · have hh := ih hv
      omega
end WordList
namespace WordList.Find

def optionEncode : Option (List Bool) → List Bool
  | none => []
  | some w => true::w

def context : List Bool → List Bool := extractPrefix
def item : List Bool → List Bool := extractPrefix ∘ discardPrefix
def accum : List Bool → List Bool := discardPrefix ∘ discardPrefix
noncomputable def context_computes : PolyComputes context := extractPrefix_computes
noncomputable def item_computes : PolyComputes item := discardPrefix_computes.comp extractPrefix_computes
noncomputable def accum_computes : PolyComputes accum := discardPrefix_computes.comp discardPrefix_computes

def operation (p : List Bool → Bool) (x : List Bool) : List Bool :=
  if accum x=[] then if p (pairBits (context x,item x)) then true::item x else [] else accum x
noncomputable def operation_computes {p : List Bool → Bool} (hp : PolyComputes (fun x=>[p x])) :
    PolyComputes (operation p) := by
  have hc := (context_computes.pair item_computes).comp hp
  have hi := item_computes.comp (prefix_computes true)
  have h₁ := hc.cond hi (const_computes [])
  have h₂ := (accum_computes.comp isEmpty_computes).cond h₁ accum_computes
  unfold operation
  simpa only [Function.comp_def,decide_eq_true_eq] using h₂

lemma operation_pack (p : List Bool → Bool) (ctx a w : List Bool) :
    Fold.operation (operation p) ctx a w=
      if a=[] then if p (pairBits (ctx,w)) then true::w else [] else a := by
  simp only [Fold.operation,operation,accum,item,context,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits]
lemma fold_result (p : List Bool → Bool) (ctx a : List Bool) (ws : List (List Bool)) :
    ws.foldl (Fold.operation (operation p) ctx) a=
      if a=[] then optionEncode (ws.find? (fun w=>p (pairBits (ctx,w)))) else a := by
  induction ws generalizing a with
  | nil => simp only [List.foldl_nil,List.find?_nil,optionEncode]; split_ifs with h <;> simp_all
  | cons w ws ih =>
    rw [List.foldl_cons,operation_pack,ih]
    by_cases ha : a=[]
    · subst a
      simp only [ite_true]
      cases hp : p (pairBits (ctx,w)) <;> simp [hp,optionEncode]
    · simp only [ha,ite_false]

noncomputable def run (p : List Bool → Bool) : List Bool → List Bool :=
  Fold.run (operation p) (3*Polynomial.X+3) ∘
    (fun x=>Fold.pack (discardPrefix x) (extractPrefix x) [])
noncomputable def run_computes {p : List Bool → Bool} (hp : PolyComputes (fun x=>[p x])) :
    PolyComputes (run p) :=
  (Fold.pack_computes discardPrefix_computes extractPrefix_computes (const_computes [])).comp
    (Fold.run_computes (operation_computes hp) (3*Polynomial.X+3))

lemma optionEncode_bound {ws : List (List Bool)} {p : List Bool → Bool} :
    (optionEncode (ws.find? p)).length≤(encode ws).length+1 := by
  cases h : ws.find? p with
  | none => simp only [optionEncode,List.length_nil]; omega
  | some w =>
    have hw : w∈ws := List.mem_of_find?_eq_some h
    have hh := length_member_le_encode hw
    simpa only [optionEncode,List.length_cons] using Nat.add_le_add_right hh 1
lemma run_encode (p : List Bool → Bool) (ctx : List Bool) (ws : List (List Bool)) :
    run p (pairBits (ctx,encode ws))=optionEncode (ws.find? (fun w=>p (pairBits (ctx,w)))) := by
  unfold run
  simp only [Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits]
  rw [Fold.run_encode (operation p) (3*Polynomial.X+3) ctx [] ws ((encode ws).length+1)]
  · simp only [fold_result,ite_true]
  · intro j
    rw [fold_result,if_pos rfl]
    have hb : (optionEncode ((ws.take j).find? (fun w=>p (pairBits (ctx,w))))).length≤
        (encode (ws.take j)).length+1 := optionEncode_bound
    have he := length_encode_append (ws.take j) (ws.drop j)
    rw [List.take_append_drop] at he
    omega
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,Fold.length_pack,List.length_nil]
    omega
end WordList.Find
namespace UnaryResources
noncomputable def copy_computes {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x=>RepeatedAppend.copies (f x).length (g x)) := by
  have hh := (hf.pair hg).comp RepeatedAppend.run_computes
  simpa only [Function.comp_def,RepeatedAppend.run_pair] using hh
lemma copies_replicate (a b : ℕ) (v : Bool) :
    RepeatedAppend.copies a (List.replicate b v)=List.replicate (a*b) v := by
  induction a with
  | zero => simp only [RepeatedAppend.copies,Nat.zero_mul,List.replicate_zero]
  | succ a ih => rw [RepeatedAppend.copies,ih,←List.replicate_add]; congr 1; ring

noncomputable def cap : PolynomialCounter (2*Polynomial.X+2) := PolynomialCounter.choose _
lemma cap_length (x : List Bool) : (cap.word x).length=2*x.length+2 := by
  rw [cap.word_length]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
def inc (x : List Bool) : List Bool := (value x+1).bits
noncomputable def inc_computes : PolyComputes inc := by
  change PolyComputes (fun x=>(value x+1).bits)
  have hh := NatOps.add id_computes (const_computes (1:ℕ).bits)
  simpa only [inc,Function.comp_def,id_eq,value_bits] using hh
lemma inc_iter (j : ℕ) : inc^[j] (0:ℕ).bits=j.bits := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih]; simp only [inc,value_bits]
noncomputable def lengthBits (x : List Bool) : List Bool :=
  BoundedIteration.run inc (pairBits (x,pairBits (cap.word x,(0:ℕ).bits)))
noncomputable def lengthBits_computes : PolyComputes lengthBits :=
  (id_computes.pair (cap.computes.pair (const_computes (0:ℕ).bits))).comp
    (BoundedIteration.run_computes inc_computes)
lemma lengthBits_eq (x : List Bool) : lengthBits x=x.length.bits := by
  unfold lengthBits
  rw [BoundedIteration.run_eq,inc_iter]
  intro j hj
  rw [inc_iter,cap_length]
  exact (WordList.Indices.bits_length_le j).trans (by omega)

def triple (x : List Bool) : List Bool := (3*value x).bits
noncomputable def triple_computes : PolyComputes triple := by
  change PolyComputes (fun x=>(3*value x).bits)
  have hh := NatOps.mul (const_computes (3:ℕ).bits) id_computes
  simpa only [triple,Function.comp_def,id_eq,value_bits] using hh
lemma triple_iter (j : ℕ) : triple^[j] (1:ℕ).bits=(3^j).bits := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih]; simp only [triple,value_bits,pow_succ']
lemma three_power_length (j : ℕ) : (3^j).bits.length≤2*j+1 := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  calc
    3^j ≤ (2^2)^j := Nat.pow_le_pow_left (by norm_num) j
    _ = 2^(2*j) := by rw [pow_mul]
    _ < 2^(2*j+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
noncomputable def threePower (x : List Bool) : List Bool :=
  BoundedIteration.run triple (pairBits (x,pairBits (cap.word x,(1:ℕ).bits)))
noncomputable def threePower_computes : PolyComputes threePower :=
  (id_computes.pair (cap.computes.pair (const_computes (1:ℕ).bits))).comp
    (BoundedIteration.run_computes triple_computes)
lemma threePower_eq (x : List Bool) : threePower x=(3^x.length).bits := by
  unfold threePower
  rw [BoundedIteration.run_eq,triple_iter]
  intro j hj
  rw [triple_iter,cap_length]
  exact (three_power_length j).trans (by omega)
end UnaryResources
namespace WordList
lemma encode_append (ws vs : List (List Bool)) : encode (ws++vs)=encode ws++encode vs := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,encode,cons,pairBits,ih,List.cons_append,List.append_assoc]
lemma copies_encode (n : ℕ) (w : List Bool) :
    RepeatedAppend.copies n (encode [w])=encode (List.replicate n w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [RepeatedAppend.copies,ih,←encode_append,←List.replicate_succ']

def repeatWords (x : List Bool) : List Bool :=
  RepeatedAppend.copies (extractPrefix x).length (encode [discardPrefix x])
noncomputable def repeatWords_computes : PolyComputes repeatWords :=
  UnaryResources.copy_computes extractPrefix_computes
    (cons_computes discardPrefix_computes (const_computes []))
lemma repeatWords_pair (u w : List Bool) : repeatWords (pairBits (u,w))=
    encode (List.replicate u.length w) := by
  simp only [repeatWords,extractPrefix_pairBits,discardPrefix_pairBits,copies_encode]
lemma repeatWords_ofFn (n : ℕ) (w : List Bool) : repeatWords (pairBits (List.replicate n true,w))=
    encode (List.ofFn (fun _ : Fin n=>w)) := by
  rw [repeatWords_pair,List.length_replicate,List.ofFn_const]
end WordList
namespace WordList
namespace Count
noncomputable def op : List Bool → List Bool := List.cons true ∘ Fold.accum
noncomputable def op_computes : PolyComputes op := Fold.accum_computes.comp (prefix_computes true)
lemma operation_eq (ctx a w : List Bool) : Fold.operation op ctx a w=true::a := by
  simp only [Fold.operation,op,Function.comp_apply,Fold.accum,discardPrefix_pairBits]
lemma fold_op (ws : List (List Bool)) (a : List Bool) (ctx : List Bool) :
    ws.foldl (Fold.operation op ctx) a=List.replicate ws.length true++a := by
  induction ws generalizing a with
  | nil => simp only [List.foldl_nil,List.length_nil,List.replicate_zero,List.nil_append]
  | cons w ws ih =>
    simp only [List.foldl_cons,operation_eq,ih,List.length_cons]
    rw [←List.singleton_append,←List.append_assoc,←List.replicate_succ',List.replicate_succ]
noncomputable def run (x : List Bool) : List Bool := Fold.run op (4*Polynomial.X+4) (Fold.pack x [] [])
noncomputable def run_computes : PolyComputes run :=
  (Fold.pack_computes id_computes (const_computes []) (const_computes [])).comp
    (Fold.run_computes op_computes (4*Polynomial.X+4))
lemma run_encode (ws : List (List Bool)) : run (encode ws)=List.replicate ws.length true := by
  unfold run
  rw [Fold.run_encode op (4*Polynomial.X+4) [] [] ws (encode ws).length]
  · simp only [fold_op,List.append_nil]
  · intro n
    simp only [fold_op,List.append_nil,List.length_replicate]
    have ht : (ws.take n).length ≤ ws.length := by simp only [List.length_take]; omega
    exact ht.trans (length_le_encode ws)
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      Fold.length_pack,List.length_nil,Nat.mul_zero,Nat.add_zero]
    omega
end Count
end WordList
namespace WordList.Flatten

def op (x : List Bool) : List Bool := Fold.accum x++Find.item x
noncomputable def op_computes : PolyComputes op := Fold.accum_computes.append Find.item_computes
lemma operation_eq (ctx a w : List Bool) : Fold.operation op ctx a w=a++w := by
  simp only [Fold.operation,op,Fold.accum,Find.item,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits]
lemma fold_eq (ws : List (List Bool)) (ctx a : List Bool) :
    ws.foldl (Fold.operation op ctx) a=a++ws.flatten := by
  induction ws generalizing a with
  | nil=>simp only [List.foldl_nil,List.flatten_nil,List.append_nil]
  | cons w ws ih=>simp only [List.foldl_cons,operation_eq,ih,List.flatten_cons,List.append_assoc]
lemma length_flatten_le (ws : List (List Bool)) : ws.flatten.length≤(encode ws).length := by
  induction ws with
  | nil=>rfl
  | cons w ws ih=>simp only [List.flatten_cons,List.length_append,encode,length_cons]; omega
noncomputable def run (x : List Bool) : List Bool := Fold.run op (3*Polynomial.X+3) (Fold.pack x [] [])
noncomputable def run_computes : PolyComputes run :=
  (Fold.pack_computes id_computes (const_computes []) (const_computes [])).comp
    (Fold.run_computes op_computes (3*Polynomial.X+3))
lemma run_encode (ws : List (List Bool)) : run (encode ws)=ws.flatten := by
  unfold run
  rw [Fold.run_encode op (3*Polynomial.X+3) [] [] ws (encode ws).length]
  · simp only [fold_eq,List.nil_append]
  · intro n
    simp only [fold_eq,List.nil_append]
    exact (length_flatten_le _).trans (length_encode_take ws n)
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      Fold.length_pack,List.length_nil,Nat.mul_zero,Nat.add_zero]
    omega
lemma encode_flatMap {α : Type*} (ws : List α) (f : α → List (List Bool)) :
    encode (ws.flatMap f)=(ws.map (fun x=>encode (f x))).flatten := by
  induction ws with
  | nil=>rfl
  | cons a ws ih=>simp only [List.flatMap_cons,encode_append,List.map_cons,List.flatten_cons,ih]
end Flatten
noncomputable def flatMapWith (f : List Bool → List Bool) : List Bool → List Bool := Flatten.run ∘ mapWith f
noncomputable def flatMapWith_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (flatMapWith f) := (mapWith_computes hf).comp Flatten.run_computes
lemma flatMapWith_encode (f : List Bool → List Bool) (ctx : List Bool) (ws : List (List Bool))
    (g : List Bool → List (List Bool)) (h : ∀ w∈ws, f (pairBits (ctx,w))=encode (g w)) :
    flatMapWith f (pairBits (ctx,encode ws))=encode (ws.flatMap g) := by
  simp only [flatMapWith,Function.comp_apply,mapWith_encode,Flatten.run_encode,Flatten.encode_flatMap]
  congr 1
  apply List.map_congr_left
  exact h
end WordList

namespace BinaryPhaseFirst
open WordList
noncomputable def natEq (x : List Bool) : Bool := decide (value (extractPrefix x)=value (discardPrefix x))
noncomputable def natEq_computes : PolyComputes (fun x=>[natEq x]) := by
  have h := (NatOps.le extractPrefix_computes discardPrefix_computes).cond
    (NatOps.le discardPrefix_computes extractPrefix_computes) (const_computes [false])
  convert h using 1
  funext x
  by_cases hl : value (extractPrefix x)≤value (discardPrefix x)
  · by_cases hr : value (discardPrefix x)≤value (extractPrefix x)
    · simp [natEq,le_antisymm hl hr]
    · have hn : value (extractPrefix x)≠value (discardPrefix x) := fun he=>hr (he ▸ le_rfl)
      simp [natEq,hl,hr,hn]
  · have hn : value (extractPrefix x)≠value (discardPrefix x) := fun he=>hl (he ▸ le_rfl)
    simp [natEq,hl,hn]

noncomputable def contains (x : List Bool) : Bool := decide (Find.run natEq x≠[])
noncomputable def contains_computes : PolyComputes (fun x=>[contains x]) := by
  have h := ((Find.run_computes natEq_computes).comp isEmpty_computes).cond
    (const_computes [false]) (const_computes [true])
  convert h using 1
  funext x
  by_cases hx : Find.run natEq x=[] <;> simp [contains,hx]

end BinaryPhaseFirst
namespace WordList
noncomputable def filterItem (p : List Bool → Bool) (x : List Bool) : List Bool :=
  if p x then encode [discardPrefix x] else []
noncomputable def filterItem_computes {p : List Bool → Bool} (hp : PolyComputes (fun x=>[p x])) :
    PolyComputes (filterItem p) := by
  have h := hp.cond (cons_computes discardPrefix_computes (const_computes [])) (const_computes [])
  change PolyComputes (fun x=>if p x then encode [discardPrefix x] else [])
  convert h using 1

noncomputable def filterWith (p : List Bool → Bool) : List Bool → List Bool := flatMapWith (filterItem p)
noncomputable def filterWith_computes {p : List Bool → Bool} (hp : PolyComputes (fun x=>[p x])) :
    PolyComputes (filterWith p) := flatMapWith_computes (filterItem_computes hp)
lemma filterWith_encode (p : List Bool → Bool) (ctx : List Bool) (ws : List (List Bool)) :
    filterWith p (pairBits (ctx,encode ws))=encode (ws.filter (fun w=>p (pairBits (ctx,w)))) := by
  unfold filterWith
  rw [flatMapWith_encode (filterItem p) ctx ws (fun w=>if p (pairBits (ctx,w)) then [w] else []) (by
    intro w _; simp only [filterItem,discardPrefix_pairBits]; split <;> rfl)]
  congr 1
  induction ws with
  | nil=>rfl
  | cons w ws ih=>cases h : p (pairBits (ctx,w)) <;> simp [h,ih]
end WordList

namespace WordList
noncomputable def lengthBits : List Bool → List Bool := UnaryResources.lengthBits ∘ Count.run
noncomputable def lengthBits_computes : PolyComputes lengthBits := Count.run_computes.comp UnaryResources.lengthBits_computes
lemma lengthBits_encode (ws : List (List Bool)) : lengthBits (encode ws)=ws.length.bits := by
  simp only [lengthBits,Function.comp_apply,Count.run_encode,UnaryResources.lengthBits_eq,List.length_replicate]
end WordList

end OAI.MetricKMedianRecovery.BitMachine
namespace OAI

namespace MetricKMedianRecovery.BitMachine.RawDrop
open WordOperations BinaryArithmetic
def step (x : List Bool) : List Bool :=
  if value (extractPrefix x)=0 then x
  else pairBits ((value (extractPrefix x)-1).bits,List.tail (discardPrefix x))
noncomputable def step_computes : PolyComputes step := by
  have hd := NatOps.sub extractPrefix_computes (const_computes [true])
  have hp := hd.pair (discardPrefix_computes.comp WordOperations.tail_computes)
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
  · rw [discardPrefix_pairBits]; exact by simp only [List.length_tail]; omega
lemma length_step (x : List Bool) : (step x).length ≤ max x.length
    (2*(extractPrefix x).length+1+(discardPrefix x).length) := by
  unfold step; split_ifs
  · exact Nat.le_max_left _ _
  · rw [pairBits_length]
    dsimp only
    have hi := decrement_length (extractPrefix x)
    have hl : (discardPrefix x).tail.length ≤ (discardPrefix x).length := by simp only [List.length_tail]; omega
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

lemma step_zero (ws : List Bool) : step (pairBits (Nat.bits 0,ws))=pairBits (Nat.bits 0,ws) := by
  simp only [step,extractPrefix_pairBits,value_bits,ite_true]
lemma step_succ (i : ℕ) (ws : List Bool) :
    step (pairBits ((i+1).bits,ws))=pairBits (i.bits,ws.tail) := by
  simp only [step,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,Nat.add_sub_cancel,
    Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false]
def run (x : List Bool) : List Bool := discardPrefix (step^[x.length] x)
noncomputable def run_computes : PolyComputes run := by
  have hi := BoundedIteration.polynomialRun_computes step_computes Polynomial.X (4*Polynomial.X+1)
  have hh := hi.comp discardPrefix_computes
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
  change PolyComputes (fun x=>discardPrefix (step^[x.length] x))
  simpa only [Function.comp_def,he] using hh
lemma drop_iterate (n i : ℕ) (ws : List Bool) (hn : ws.length≤n) :
    discardPrefix (step^[n] (pairBits (i.bits,ws)))=ws.drop i := by
  induction n generalizing i ws with
  | zero=>
    have hw : ws=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst ws
    simp only [Function.iterate_zero_apply,discardPrefix_pairBits,List.drop_nil]
  | succ n ih=>
    cases i with
    | zero=>rw [Function.iterate_fixed (step_zero ws),discardPrefix_pairBits,List.drop_zero]
    | succ i=>
      rw [Function.iterate_succ_apply,step_succ]
      have hl : ws.tail.length≤n := by simp only [List.length_tail]; omega
      rw [ih i ws.tail hl]
      cases ws with
      | nil=>simp only [List.tail_nil,List.drop_nil]
      | cons w ws=>rfl
lemma run_encode (i : ℕ) (ws : List Bool) :
    run (pairBits (i.bits,ws))=ws.drop i := by
  apply drop_iterate
  rw [pairBits_length]
  dsimp only
  omega
end MetricKMedianRecovery.BitMachine.RawDrop
end OAI

namespace OAI

namespace MetricKMedianRecovery.BitMachine.RawUnary
open WordOperations
lemma copies_singleton (n : ℕ) (b : Bool) : RepeatedAppend.copies n [b]=List.replicate n b := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [RepeatedAppend.copies,ih,List.replicate_succ']
def run (x : List Bool) : List Bool := List.replicate x.length true
noncomputable def run_computes : PolyComputes run := by
  have hh:=UnaryResources.copy_computes id_computes (const_computes [true])
  unfold run
  simpa only [id_eq,copies_singleton] using hh
lemma run_length (x : List Bool) : (run x).length=x.length := List.length_replicate
end MetricKMedianRecovery.BitMachine.RawUnary

end OAI
