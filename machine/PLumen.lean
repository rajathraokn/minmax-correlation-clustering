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
import PSpan
namespace OAI
namespace MetricKMedianRecovery.RationalHeight
lemma list_sum (xs : List ℚ) (b : ℕ) (hx : ∀ q∈xs,Height q b) :
    Height xs.sum (xs.length*(b+1)) := by
  induction xs with
  | nil => simpa using zero 0
  | cons x xs ih =>
    simp only [List.sum_cons,List.length_cons]
    have hh := (hx x (by simp)).add (ih (fun q hq=>hx q (by simp [hq])))
    convert hh using 1; ring
end MetricKMedianRecovery.RationalHeight

end OAI
namespace OAI

namespace MetricKMedianRecovery.BitMachine

attribute [local irreducible] WordList.mapWith WordList.Indices.run WordList.Lookup.run
  WordList.Fold.run IntegerArray.sumWords IntegerArray.dotWords IntegerArray.dotListsWords
open WordOperations BinaryArithmetic
namespace WordList
lemma lookup_ofFn {n : ℕ} (i : Fin n) (f : Fin n → List Bool) :
    Lookup.run (pairBits (i.val.bits,encode (List.ofFn f)))=f i := by
  rw [Lookup.run_encode]
  simp only [List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some]
lemma mapWith_ofFn {n : ℕ} (f : List Bool → List Bool) (d : List Bool) (g : Fin n → List Bool) :
    mapWith f (pairBits (d,encode (List.ofFn g)))=encode (List.ofFn (fun i=>f (pairBits (d,g i)))) := by
  rw [mapWith_encode,List.map_ofFn]
  rfl
lemma indices_ofFn {n : ℕ} (f : Fin n → List Bool) :
    Indices.run (encode (List.ofFn f))=encode (List.ofFn (fun i : Fin n=>i.val.bits)) := by
  rw [Indices.run_encode,List.length_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
end WordList
namespace BinaryRational
lemma encode_height {q : ℚ} {b : ℕ} (hq : RationalHeight.Height q b) :
    (encode q).length≤3*b+6 := by
  have hn := Nat.size_le_size hq.1
  have hd := Nat.size_le_size hq.2
  rw [Nat.size_pow] at hn hd
  rw [encode_length]
  omega
lemma input_height (q : ℚ) : RationalHeight.Height q (encode q).length := by
  rw [encode_length]
  constructor
  · apply Nat.le_of_lt
    apply Nat.size_le.mp
    omega
  · apply Nat.le_of_lt
    apply Nat.size_le.mp
    omega
end BinaryRational
namespace RationalArray
open RationalHeight
lemma input_height (xs : List ℚ) (q : ℚ) (hq : q∈xs) : Height q (encode xs).length := by
  exact (BinaryRational.input_height q).mono
    (WordList.length_member_le_encode (List.mem_map.mpr ⟨q,hq,rfl⟩))
noncomputable def addOp : List Bool → List Bool := BinaryRational.addWords ∘ discardPrefix
noncomputable def addOp_computes : PolyComputes addOp := discardPrefix_computes.comp BinaryRational.addWords_computes
lemma fold_add (xs : List ℚ) (a : ℚ) (ctx : List Bool) :
    (xs.map BinaryRational.encode).foldl (WordList.Fold.operation addOp ctx) (BinaryRational.encode a)=
      BinaryRational.encode (a+xs.sum) := by
  induction xs generalizing a with
  | nil => simp only [List.map_nil,List.foldl_nil,List.sum_nil,add_zero]
  | cons x xs ih =>
    have hop : WordList.Fold.operation addOp ctx (BinaryRational.encode a) (BinaryRational.encode x)=
        BinaryRational.encode (a+x) := by
      simp only [WordList.Fold.operation,addOp,Function.comp_apply,discardPrefix_pairBits,BinaryRational.addWords_pair]
      rw [add_comm]
    rw [List.map_cons,List.foldl_cons,hop,ih,List.sum_cons,add_assoc]
noncomputable def sumInput (x : List Bool) : List Bool :=
  WordList.Fold.pack x [] (BinaryRational.encode 0)
noncomputable def sumInput_computes : PolyComputes sumInput :=
  WordList.Fold.pack_computes id_computes (const_computes []) (const_computes (BinaryRational.encode 0))
noncomputable def sumWords : List Bool → List Bool :=
  (WordList.Fold.run addOp (20*(Polynomial.X+1)^2)) ∘ sumInput
noncomputable def sumWords_computes : PolyComputes sumWords := sumInput_computes.comp
  (WordList.Fold.run_computes addOp_computes (20*(Polynomial.X+1)^2))
lemma sumWords_encode (xs : List ℚ) : sumWords (encode xs)=BinaryRational.encode xs.sum := by
  let L := (encode xs).length
  have hn : xs.length≤L := by
    simpa only [List.length_map,L,encode] using WordList.length_le_encode (xs.map BinaryRational.encode)
  unfold sumWords
  simp only [Function.comp_apply,sumInput,encode]
  rw [WordList.Fold.run_encode addOp (20*(Polynomial.X+1)^2) [] (BinaryRational.encode 0)
    (xs.map BinaryRational.encode) (3*(L*(L+1))+6)]
  · simpa only [zero_add] using fold_add xs 0 []
  · intro n
    rw [←List.map_take,fold_add,zero_add]
    have hh := list_sum (xs.take n) L (fun q hq=>input_height xs q (List.mem_of_mem_take hq))
    have ht : (xs.take n).length≤L := by simp only [List.length_take]; omega
    exact (BinaryRational.encode_height hh).trans (by gcongr)
  · have hs : L≤(WordList.Fold.pack (WordList.encode (xs.map BinaryRational.encode)) []
        (BinaryRational.encode 0)).length := by
      rw [WordList.Fold.length_pack]
      change L≤2*L+2*[].length+(BinaryRational.encode 0).length+2
      omega
    have hp := Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) 2
    simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,List.length_nil,Nat.mul_zero,Nat.add_zero]
    change 2*L+3*(L*(L+1))+6+2≤_
    nlinarith
noncomputable def sum : Turing.TapePoly encode BinaryRational.encode List.sum :=
  sumWords_computes.reencode _ _ sumWords_encode

noncomputable def mulOp : List Bool → List Bool := BinaryRational.mulWords ∘ discardPrefix
noncomputable def mulOp_computes : PolyComputes mulOp := discardPrefix_computes.comp BinaryRational.mulWords_computes
def encodePairs (xs : List (ℚ×ℚ)) : List Bool :=
  WordList.encode (xs.map (fun p=>pairBits (BinaryRational.encode p.1,BinaryRational.encode p.2)))
noncomputable def dotWords : List Bool → List Bool :=
  sumWords ∘ ((WordList.mapWith mulOp) ∘ (fun x=>pairBits ([],x)))
noncomputable def dotWords_computes : PolyComputes dotWords :=
  (IntegerArray.prefixEmpty_computes.comp (WordList.mapWith_computes mulOp_computes)).comp sumWords_computes
lemma dotWords_encode (xs : List (ℚ×ℚ)) :
    dotWords (encodePairs xs)=BinaryRational.encode (xs.map (fun p=>p.1*p.2)).sum := by
  simp only [dotWords,Function.comp_apply,encodePairs,WordList.mapWith_encode,List.map_map,
    Function.comp_def,mulOp,discardPrefix_pairBits,BinaryRational.mulWords_pair]
  simpa only [encode,List.map_map,Function.comp_def] using sumWords_encode (xs.map (fun p=>p.1*p.2))
noncomputable def dotListsWords : List Bool → List Bool := dotWords ∘ WordList.Zip.run
noncomputable def dotListsWords_computes : PolyComputes dotListsWords := WordList.Zip.run_computes.comp dotWords_computes
lemma dotListsWords_encode (xs ys : List ℚ) :
    dotListsWords (pairBits (encode xs,encode ys))=BinaryRational.encode ((xs.zip ys).map (fun p=>p.1*p.2)).sum := by
  simp only [dotListsWords,Function.comp_apply,encode,WordList.Zip.run_encode,List.zip_map]
  simpa only [encodePairs,List.map_map,Function.comp_def,Prod.map] using dotWords_encode (xs.zip ys)
end RationalArray
attribute [irreducible] RationalArray.sumWords RationalArray.dotWords RationalArray.dotListsWords
namespace RationalMatrix
open WordList

def rowEncode {n : ℕ} (v : Fin n → ℚ) : List Bool := RationalArray.encode (List.ofFn v)
def encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  WordList.encode (List.ofFn (fun i=>rowEncode (A i)))
lemma rowEncode_eq {n : ℕ} (v : Fin n → ℚ) :
    rowEncode v=WordList.encode (List.ofFn (fun i=>BinaryRational.encode (v i))) := by
  simp only [rowEncode,RationalArray.encode,List.map_ofFn,Function.comp_def]

def swapWords (x : List Bool) : List Bool := pairBits (discardPrefix x,extractPrefix x)
noncomputable def swapWords_computes : PolyComputes swapWords :=
  discardPrefix_computes.pair extractPrefix_computes
lemma dotListsWords_ofFn {n : ℕ} (u v : Fin n → ℚ) :
    RationalArray.dotListsWords (pairBits (rowEncode u,rowEncode v))=BinaryRational.encode (∑ i,u i*v i) := by
  rw [rowEncode,rowEncode,RationalArray.dotListsWords_encode]
  congr 1
  have hz : ((List.ofFn u).zip (List.ofFn v)).map (fun p=>p.1*p.2)=List.ofFn (fun i=>u i*v i) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_map,List.getElem_zip,List.getElem_ofFn]
  rw [hz,List.sum_ofFn]
end RationalMatrix
namespace RationalMatrix
open WordList
lemma dimension_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : n≤(encode A).length := by
  rw [encode]
  simpa only [List.length_ofFn] using length_le_encode (List.ofFn (fun i=>rowEncode (A i)))
lemma entry_length_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (BinaryRational.encode (A i j)).length≤(encode A).length := by
  have hr := length_member_le_encode (List.mem_ofFn.mpr ⟨i,rfl⟩ : rowEncode (A i)∈List.ofFn (fun i=>rowEncode (A i)))
  have he := length_member_le_encode (List.mem_ofFn.mpr ⟨j,rfl⟩ : BinaryRational.encode (A i j)∈List.ofFn (fun j=>BinaryRational.encode (A i j)))
  rw [←rowEncode_eq] at he
  exact he.trans hr
lemma input_height {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    RationalHeight.Height (A i j) (encode A).length :=
  (BinaryRational.input_height (A i j)).mono (entry_length_bound A i j)
lemma encode_height {n b : ℕ} (F : Matrix (Fin n) (Fin n) ℚ)
    (hF : ∀ i j,RationalHeight.Height (F i j) b) :
    (encode F).length≤n*(2*(n*(6*b+14))+2) := by
  have hr (i : Fin n) : (rowEncode (F i)).length≤n*(6*b+14) := by
    rw [rowEncode_eq]
    have hh := encode_le_bound (List.ofFn (fun j=>BinaryRational.encode (F i j))) (3*b+6) (by
      intro w hw
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
      exact BinaryRational.encode_height (hF i j))
    simp only [List.length_ofFn] at hh
    convert hh using 1; ring
  have hh := encode_le_bound (List.ofFn (fun i=>rowEncode (F i))) (n*(6*b+14)) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact hr i)
  rw [encode]
  simpa only [List.length_ofFn] using hh

end RationalMatrix
open WordOperations BinaryArithmetic RationalLinearFeasibility
namespace BinaryRow
open RationalMatrix

def encode {n : ℕ} (r : Row n) : List Bool := pairBits (rowEncode r.coeff,BinaryRational.encode r.bound)
def rowsEncode {n : ℕ} (rows : List (Row n)) : List Bool := WordList.encode (rows.map encode)
def bound : List Bool → List Bool := discardPrefix ∘ discardPrefix
def coeff : List Bool → List Bool := extractPrefix ∘ discardPrefix
noncomputable def bound_computes : PolyComputes bound := discardPrefix_computes.comp discardPrefix_computes
noncomputable def coeff_computes : PolyComputes coeff := discardPrefix_computes.comp extractPrefix_computes
def dotInput (x : List Bool) : List Bool := pairBits (coeff x,extractPrefix x)
noncomputable def dotInput_computes : PolyComputes dotInput := coeff_computes.pair extractPrefix_computes
noncomputable def dot : List Bool → List Bool := RationalArray.dotListsWords ∘ dotInput
noncomputable def dot_computes : PolyComputes dot := dotInput_computes.comp RationalArray.dotListsWords_computes
noncomputable def good (x : List Bool) : Bool := decide (BinaryRational.decode (dot x)≤BinaryRational.decode (bound x))
noncomputable def good_computes : PolyComputes (fun x=>[good x]) := by
  have hh := ((RatOps.ofWords dot_computes).pair (RatOps.ofWords bound_computes)).comp BinaryRational.leWords_computes
  simpa only [good,Function.comp_def,BinaryRational.leWords_pair] using hh
noncomputable def bad (x : List Bool) : Bool := !good x
noncomputable def bad_computes : PolyComputes (fun x=>[bad x]) := by
  have hh := good_computes.cond (const_computes [false]) (const_computes [true])
  change PolyComputes (fun x=>[!good x])
  convert hh using 1
  funext x
  cases good x <;> rfl
lemma bad_pack {n : ℕ} (r : Row n) (c : Fin n → ℚ) :
    bad (pairBits (rowEncode c,encode r))=decide (r.bound<r.value c) := by
  simp only [bad,good,dot,Function.comp_apply,dotInput,coeff,bound,encode,
    extractPrefix_pairBits,discardPrefix_pairBits,RationalMatrix.dotListsWords_ofFn,
    BinaryRational.decode_encode,Row.value]
  simp only [←decide_not,not_le]

lemma find_map {n : ℕ} (rows : List (Row n)) (c : Fin n → ℚ) :
    (rows.map encode).find? (fun w=>bad (pairBits (rowEncode c,w)))=
      (Ellipsoid.badRow rows c).map encode := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.map_cons,List.find?_cons,bad_pack,Ellipsoid.badRow] at *
    split <;> simp_all
noncomputable def run : List Bool → List Bool := WordList.Find.run bad
noncomputable def run_computes : PolyComputes run := WordList.Find.run_computes bad_computes
lemma run_pack {n : ℕ} (rows : List (Row n)) (c : Fin n → ℚ) :
    run (pairBits (rowEncode c,rowsEncode rows))=
      WordList.Find.optionEncode ((Ellipsoid.badRow rows c).map encode) := by
  rw [run,rowsEncode,WordList.Find.run_encode,find_map]
end BinaryRow
end MetricKMedianRecovery.BitMachine

end OAI

#print axioms OAI.MetricKMedianRecovery.RationalHeight.list_sum
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.lookup_ofFn
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.mapWith_ofFn
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.indices_ofFn
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.encode_height
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.input_height
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.input_height
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.addOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.addOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.fold_add
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.sumInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.sumInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.sumWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.sumWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.sumWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.sum
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.mulOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.mulOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.encodePairs
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.dotWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.dotWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.dotWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.dotListsWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.dotListsWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalArray.dotListsWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.rowEncode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.rowEncode_eq
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.swapWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.swapWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.dotListsWords_ofFn
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.dimension_bound
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.entry_length_bound
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.input_height
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.encode_height
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.rowsEncode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.bound
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.coeff
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.bound_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.coeff_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.dotInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.dotInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.dot
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.dot_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.good
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.good_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.bad
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.bad_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.bad_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.find_map
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRow.run_pack
