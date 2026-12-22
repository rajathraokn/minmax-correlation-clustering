import Polylog.BitNumbers

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Modules regrouped and
imports narrowed for Lean 4.37. Selection based on the previous
Astra upper bound with the local arithmetic and matrix encodings. -/

namespace OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic

-- Source Machines/LoopInput.lean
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

-- Source Encoding/OptionEncode.lean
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
    rw [fold_result,ite_eq_left rfl]
    have hb : (optionEncode ((ws.take j).find? (fun w=>p (pairBits (ctx,w))))).length≤
        (encode (ws.take j)).length+1 := optionEncode_bound
    have he := length_encode_append (ws.take j) (ws.drop j)
    rw [List.take_append_drop] at he
    omega
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,Fold.length_pack,List.length_nil]
    omega
end WordList.Find

-- Source Branching/CopyComputes.lean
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

end OAI.MetricKMedianRecovery.BitMachine
