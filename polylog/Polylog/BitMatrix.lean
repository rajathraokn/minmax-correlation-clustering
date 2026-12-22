import Polylog.BitScan

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Modules regrouped and
imports narrowed for Lean 4.37. Selection based on the previous
Astra upper bound with the local arithmetic and matrix encodings. -/

-- Source Encoding/RowEncode.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine

attribute [local irreducible] WordList.mapWith WordList.Indices.run WordList.Lookup.run
  WordList.Fold.run IntegerArray.sumWords IntegerArray.dotWords IntegerArray.dotListsWords
open WordOperations BinaryArithmetic
namespace WordList
lemma lookup_ofFn {n : ℕ} (i : Fin n) (f : Fin n → List Bool) :
    Lookup.run (pairBits (i.val.bits,encode (List.ofFn f)))=f i := by
  rw [Lookup.run_encode]
  simp only [List.getElem?_ofFn,i.isLt,dite_eq_left,Option.getD_some]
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

-- Source Encoding/Encode2.lean
namespace RationalArray
open RationalHeight
def encode (xs : List ℚ) : List Bool := WordList.encode (xs.map BinaryRational.encode)
lemma input_height (xs : List ℚ) (q : ℚ) (hq : q∈xs) : Height q (encode xs).length := by
  exact (BinaryRational.input_height q).mono
    (WordList.length_member_le_encode (List.mem_map.mpr ⟨q,hq,rfl⟩))

-- Reuse the linear prefix bound in WordSum for the ellipsoid as well.
open Polylog.Fund.Packed
noncomputable def dotListsWords := Numeric.dotWords
noncomputable def dotListsWords_computes : PolyComputes dotListsWords := Numeric.dot_machine
lemma dotListsWords_encode (xs ys : List ℚ) :
    dotListsWords (pairBits (encode xs,encode ys)) =
      BinaryRational.encode ((xs.zip ys).map (fun p => p.1*p.2)).sum := by
  have eq := Numeric.dot_correct (xs.toArray,ys.toArray)
  simp only [Numeric.pairArrays,Numeric.inner,Numeric.scalars_eq] at eq
  exact eq
end RationalArray
attribute [irreducible] RationalArray.dotListsWords

-- Source Encoding/Encode2.lean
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
def columnOp : List Bool → List Bool := (WordList.mapWith Lookup.run) ∘ swapWords
noncomputable def columnMap_computes : PolyComputes (WordList.mapWith Lookup.run) :=
  mapWith_computes Lookup.run_computes
noncomputable def columnOp_computes : PolyComputes columnOp :=
  PolyComputes.comp (f:=swapWords) (g:=WordList.mapWith Lookup.run) swapWords_computes columnMap_computes
lemma columnOp_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    columnOp (pairBits (encode A,j.val.bits))=rowEncode (fun i=>A i j) := by
  simp only [columnOp,Function.comp_apply,swapWords,discardPrefix_pairBits,extractPrefix_pairBits,encode,mapWith_ofFn,rowEncode_eq,
    lookup_ofFn]

noncomputable def matrixIndices (x : List Bool) : List Bool := pairBits (x,Indices.run x)
noncomputable def matrixIndices_computes : PolyComputes matrixIndices := id_computes.pair Indices.run_computes
noncomputable def transposeWords : List Bool → List Bool := (mapWith columnOp) ∘ matrixIndices
noncomputable def transposeMap_computes : PolyComputes (mapWith columnOp) := mapWith_computes columnOp_computes
noncomputable def transposeWords_computes : PolyComputes transposeWords :=
  PolyComputes.comp (f:=matrixIndices) (g:=mapWith columnOp) matrixIndices_computes transposeMap_computes
lemma transposeWords_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    transposeWords (encode A)=encode A.transpose := by
  simp only [transposeWords,Function.comp_apply,matrixIndices]
  have hi := indices_ofFn (fun i=>rowEncode (A i))
  change Indices.run (encode A)=_ at hi
  rw [hi,mapWith_ofFn]
  simp only [columnOp_encode]
  rfl

noncomputable def rightRowOp : List Bool → List Bool := (mapWith RationalArray.dotListsWords) ∘ swapWords
noncomputable def rightRowMap_computes : PolyComputes (mapWith RationalArray.dotListsWords) :=
  mapWith_computes RationalArray.dotListsWords_computes
noncomputable def rightRowOp_computes : PolyComputes rightRowOp :=
  PolyComputes.comp (f:=swapWords) (g:=mapWith RationalArray.dotListsWords)
    swapWords_computes rightRowMap_computes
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
lemma rightRowOp_encode {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (u : Fin n → ℚ) :
    rightRowOp (pairBits (encode B.transpose,rowEncode u))=
      rowEncode (fun j=>∑ i,u i*B i j) := by
  simp only [rightRowOp,Function.comp_apply,swapWords,extractPrefix_pairBits,discardPrefix_pairBits]
  rw [encode,mapWith_ofFn]
  change WordList.encode (List.ofFn (fun j=>RationalArray.dotListsWords
    (pairBits (rowEncode u,rowEncode (fun i=>B i j)))))=_
  simp only [dotListsWords_ofFn]
  exact (rowEncode_eq _).symm
noncomputable def mulInput (x : List Bool) : List Bool :=
  pairBits (transposeWords (discardPrefix x),extractPrefix x)
noncomputable def mulInput_computes : PolyComputes mulInput := by
  unfold mulInput
  simpa only [Function.comp_def] using
    (PolyComputes.pair (f:=transposeWords ∘ discardPrefix) (g:=extractPrefix)
    (PolyComputes.comp (f:=discardPrefix) (g:=transposeWords)
      discardPrefix_computes transposeWords_computes) extractPrefix_computes)
noncomputable def mulWords : List Bool → List Bool := (mapWith rightRowOp) ∘ mulInput
noncomputable def mulMap_computes : PolyComputes (mapWith rightRowOp) := mapWith_computes rightRowOp_computes
noncomputable def mulWords_computes : PolyComputes mulWords :=
  PolyComputes.comp (f:=mulInput) (g:=mapWith rightRowOp) mulInput_computes mulMap_computes
lemma mulWords_encode {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    mulWords (pairBits (encode A,encode B))=encode (A*B) := by
  simp only [mulWords,Function.comp_apply,mulInput,extractPrefix_pairBits,discardPrefix_pairBits,transposeWords_encode]
  unfold encode
  rw [mapWith_ofFn]
  change WordList.encode (List.ofFn (fun i=>rightRowOp (pairBits (encode B.transpose,rowEncode (A i)))) )=_
  simp only [rightRowOp_encode]
  rfl
noncomputable def multiplication {n : ℕ} : Turing.TM2ComputableInPolyTime
    (fun p : Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ=>pairBits (encode p.1,encode p.2))
    encode (fun p=>p.1*p.2) :=
  mulWords_computes.reencode _ _ (fun p=>mulWords_encode p.1 p.2)
end RationalMatrix
end MetricKMedianRecovery.BitMachine

end OAI
