import Polylog.BitMatrix

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Modules regrouped and
imports narrowed for Lean 4.37. Selection based on the previous
Astra upper bound with the local arithmetic and matrix encodings. -/

-- Source Machines/LoopInput2.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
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

-- Source Encoding/OptionEncode.lean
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
  rfl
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

-- Source Recovery/GetRow2.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace RationalMatrix
open WordList

def getRow : List Bool → List Bool := Lookup.run ∘ swapWords
noncomputable def getRow_computes : PolyComputes getRow := swapWords_computes.comp Lookup.run_computes
lemma getRow_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    getRow (pairBits (encode A,i.val.bits))=rowEncode (A i) := by
  simp only [getRow,Function.comp_apply,swapWords,extractPrefix_pairBits,discardPrefix_pairBits,
    encode,lookup_ofFn]

def entryInput (x : List Bool) : List Bool := pairBits (discardPrefix x,getRow (extractPrefix x))
noncomputable def entryInput_computes : PolyComputes entryInput :=
  discardPrefix_computes.pair (extractPrefix_computes.comp getRow_computes)
def getEntry : List Bool → List Bool := Lookup.run ∘ entryInput
noncomputable def getEntry_computes : PolyComputes getEntry := entryInput_computes.comp Lookup.run_computes
lemma getEntry_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    getEntry (pairBits (pairBits (encode A,i.val.bits),j.val.bits))=BinaryRational.encode (A i j) := by
  simp only [getEntry,Function.comp_apply,entryInput,extractPrefix_pairBits,discardPrefix_pairBits,
    getRow_encode,rowEncode_eq,lookup_ofFn]

end RationalMatrix
end MetricKMedianRecovery.BitMachine

end OAI
