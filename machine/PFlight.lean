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
import PWing
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace RationalMatrix
open WordList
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
def diagInput (x : List Bool) : List Bool := pairBits (x,discardPrefix x)
noncomputable def diagInput_computes : PolyComputes diagInput := id_computes.pair discardPrefix_computes
def diagAt : List Bool → List Bool := getEntry ∘ diagInput
noncomputable def diagAt_computes : PolyComputes diagAt := diagInput_computes.comp getEntry_computes
lemma diagAt_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    diagAt (pairBits (encode A,i.val.bits))=BinaryRational.encode (A i i) := by
  simp only [diagAt,Function.comp_apply,diagInput,discardPrefix_pairBits,getEntry_encode]

def contextMatrix (x : List Bool) : List Bool := extractPrefix (extractPrefix x)
def contextIndex (x : List Bool) : List Bool := discardPrefix (extractPrefix x)
noncomputable def contextMatrix_computes : PolyComputes contextMatrix := extractPrefix_computes.comp extractPrefix_computes
noncomputable def contextIndex_computes : PolyComputes contextIndex := extractPrefix_computes.comp discardPrefix_computes
def tailDiagInput (x : List Bool) : List Bool := pairBits (contextMatrix x,discardPrefix x)
noncomputable def tailDiagInput_computes : PolyComputes tailDiagInput := contextMatrix_computes.pair discardPrefix_computes
def tailDiagValue : List Bool → List Bool := diagAt ∘ tailDiagInput
noncomputable def tailDiagValue_computes : PolyComputes tailDiagValue := tailDiagInput_computes.comp diagAt_computes

def tailDiagOp (x : List Bool) : List Bool :=
  if value (discardPrefix x)≤value (contextIndex x) then BinaryRational.encode 0 else tailDiagValue x
noncomputable def tailDiagOp_computes : PolyComputes tailDiagOp := by
  have hh := (NatOps.le discardPrefix_computes contextIndex_computes).cond
    (const_computes (BinaryRational.encode 0)) tailDiagValue_computes
  unfold tailDiagOp
  simpa only [decide_eq_true_eq] using hh
lemma tailDiagOp_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i k : Fin n) :
    tailDiagOp (pairBits (pairBits (encode A,i.val.bits),k.val.bits))=
      BinaryRational.encode (if i<k then A k k else 0) := by
  rw [tailDiagOp,contextIndex,extractPrefix_pairBits,discardPrefix_pairBits,discardPrefix_pairBits,
    value_bits,value_bits]
  by_cases h : i < k
  · rw [if_neg (show ¬ k.val ≤ i.val by omega),if_pos h,tailDiagValue,Function.comp_apply,
      tailDiagInput,contextMatrix,extractPrefix_pairBits,extractPrefix_pairBits,
      discardPrefix_pairBits,diagAt_encode]
  · rw [if_pos (show k.val ≤ i.val by omega),if_neg h]

noncomputable def tailDiagMapInput (x : List Bool) : List Bool :=
  pairBits (x,Indices.run (extractPrefix x))
noncomputable def tailDiagMapInput_computes : PolyComputes tailDiagMapInput :=
  id_computes.pair (extractPrefix_computes.comp Indices.run_computes)
noncomputable def tailDiagMap : List Bool → List Bool := (mapWith tailDiagOp) ∘ tailDiagMapInput
noncomputable def tailDiagMap_computes : PolyComputes tailDiagMap :=
  tailDiagMapInput_computes.comp (mapWith_computes tailDiagOp_computes)
noncomputable def tailDiag : List Bool → List Bool := RationalArray.sumWords ∘ tailDiagMap
noncomputable def tailDiag_computes : PolyComputes tailDiag := tailDiagMap_computes.comp RationalArray.sumWords_computes
lemma tailDiag_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    tailDiag (pairBits (encode A,i.val.bits))=BinaryRational.encode (∑ k∈Finset.Ioi i,A k k) := by
  have hi := indices_ofFn (fun i=>rowEncode (A i))
  change Indices.run (encode A)=_ at hi
  simp only [tailDiag,Function.comp_apply,tailDiagMap,tailDiagMapInput,extractPrefix_pairBits,hi,
    mapWith_ofFn,tailDiagOp_encode]
  have he := RationalArray.sumWords_encode (List.ofFn (fun k : Fin n=>if i<k then A k k else 0))
  simp only [RationalArray.encode,List.map_ofFn,Function.comp_def,List.sum_ofFn] at he
  rw [he]
  congr 1
  rw [←Finset.sum_filter]
  simp only [Finset.filter_lt_eq_Ioi]

noncomputable def negDiag : List Bool → List Bool :=
  BinaryRational.negWords ∘ tailDiag ∘ extractPrefix
noncomputable def negDiag_computes : PolyComputes negDiag :=
  (extractPrefix_computes.comp tailDiag_computes).comp BinaryRational.negWords_computes
noncomputable def muEntry (x : List Bool) : List Bool :=
  if value (discardPrefix x)≤value (contextIndex x) then
    if value (contextIndex x)≤value (discardPrefix x) then negDiag x else BinaryRational.encode 0
  else getEntry x
noncomputable def muEntry_computes : PolyComputes muEntry := by
  have hl := NatOps.le discardPrefix_computes contextIndex_computes
  have hr := NatOps.le contextIndex_computes discardPrefix_computes
  have hh := hl.cond (hr.cond negDiag_computes (const_computes (BinaryRational.encode 0))) getEntry_computes
  unfold muEntry
  simpa only [decide_eq_true_eq] using hh

def mu {n : ℕ} (F : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j=>if i<j then F i j else if i=j then -(∑ k∈Finset.Ioi i,F k k) else 0
lemma muEntry_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    muEntry (pairBits (pairBits (encode A,i.val.bits),j.val.bits))=BinaryRational.encode (mu A i j) := by
  simp only [muEntry,contextIndex,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,
    negDiag,Function.comp_apply,tailDiag_encode,BinaryRational.negWords_encode,getEntry_encode,mu]
  split_ifs <;> try rfl
  all_goals omega

noncomputable def muRow : List Bool → List Bool := (mapWith muEntry) ∘ tailDiagMapInput
noncomputable def muRow_computes : PolyComputes muRow :=
  tailDiagMapInput_computes.comp (mapWith_computes muEntry_computes)
lemma muRow_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    muRow (pairBits (encode A,i.val.bits))=rowEncode (mu A i) := by
  have hi := indices_ofFn (fun i=>rowEncode (A i))
  change Indices.run (encode A)=_ at hi
  simp only [muRow,Function.comp_apply,tailDiagMapInput,extractPrefix_pairBits,hi,mapWith_ofFn,muEntry_encode]
  exact (rowEncode_eq _).symm
noncomputable def muWords : List Bool → List Bool := (mapWith muRow) ∘ matrixIndices
noncomputable def muWords_computes : PolyComputes muWords := matrixIndices_computes.comp (mapWith_computes muRow_computes)
lemma muWords_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : muWords (encode A)=encode (mu A) := by
  have hi := indices_ofFn (fun i=>rowEncode (A i))
  change Indices.run (encode A)=_ at hi
  simp only [muWords,Function.comp_apply,matrixIndices,hi,mapWith_ofFn,muRow_encode]
  rfl

lemma mu_mul {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℚ) :
    mu F*A=BirdDet.Spec.stepEntry A F := by
  ext i j
  rw [Matrix.mul_apply,BirdDet.Spec.stepEntry_eq,Matrix.of_apply]
  simp only [mu,ite_mul,zero_mul]
  rw [Finset.sum_ite,Finset.sum_ite]
  have hn : (Finset.univ.filter fun k : Fin n=>i<k)=Finset.Ioi i := by ext k; simp
  rw [hn]
  have he : (Finset.univ.filter fun k : Fin n=>¬i<k).filter (fun k=>i=k)={i} := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · exact fun h=>h.2.symm
    · intro h
      subst k
      simp
  rw [he,Finset.sum_singleton,Finset.sum_const_zero,add_zero]
  exact add_comm _ _
noncomputable def stepInput (x : List Bool) : List Bool := pairBits (muWords (discardPrefix x),extractPrefix x)
noncomputable def stepInput_computes : PolyComputes stepInput := by
  unfold stepInput
  simpa only [Function.comp_def] using
    (PolyComputes.pair (f:=muWords ∘ discardPrefix) (g:=extractPrefix)
      (PolyComputes.comp (f:=discardPrefix) (g:=muWords)
        discardPrefix_computes muWords_computes) extractPrefix_computes)
noncomputable def stepWords (x : List Bool) : List Bool := mulWords (stepInput x)
noncomputable def stepWords_computes : PolyComputes stepWords := by
  unfold stepWords
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=stepInput) (g:=mulWords) stepInput_computes mulWords_computes)
lemma stepWords_apply (x : List Bool) : stepWords x=mulWords (stepInput x) := rfl
lemma stepInput_pair (a f : List Bool) : stepInput (pairBits (a,f))=pairBits (muWords f,a) := by
  simp only [stepInput,discardPrefix_pairBits,extractPrefix_pairBits]
lemma stepWords_encode {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℚ) :
    stepWords (pairBits (encode A,encode F))=encode (BirdDet.Spec.stepEntry A F) := by
  rw [stepWords_apply,stepInput_pair,muWords_encode,mulWords_encode,mu_mul]

end RationalMatrix
end MetricKMedianRecovery.BitMachine

end OAI
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace RationalMatrix
open WordList

lemma tail_encode (ws : List (List Bool)) : WordList.tail (WordList.encode ws) = WordList.encode ws.tail := by
  cases ws with
  | nil => rfl
  | cons w ws => exact WordList.tail_cons _ _
lemma head_ofFn {n : ℕ} (f : Fin (n+1) → List Bool) :
    WordList.head (WordList.encode (List.ofFn f)) = f 0 := by
  rw [List.ofFn_succ,WordList.encode,WordList.head_cons]
lemma iterate_length_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) {t : ℕ} (ht : t≤n) :
    (encode (MetricKMedianRecovery.BirdRationalIteration.iterate A t)).length≤80*((encode A).length+1)^6 := by
  let L := (encode A).length
  let P := L+1
  have hn : n≤L := dimension_bound A
  have hp : 1≤P := by omega
  have hp₂ : 1≤P^2 := one_le_pow₀ hp
  have hp₂₄ : P^2≤P^4 := Nat.pow_le_pow_right hp (by omega)
  have hn₂ : 2*n*n+1≤3*P^2 := by dsimp [P]; nlinarith
  have hb : (t+1)*((2*n*n+1)*L)+t*(n+1)≤4*P^4 := by
    have h₁ : (t+1)*((2*n*n+1)*L)≤P*((3*P^2)*P) := by
      gcongr <;> omega
    have h₂ : t*(n+1)≤P*P := by gcongr <;> omega
    nlinarith
  have hh := encode_height (MetricKMedianRecovery.BirdRationalIteration.iterate A t)
    (MetricKMedianRecovery.BirdRationalIteration.iterate_height A (input_height A) t)
  have hp₁₆ : P≤P^6 := by simpa using Nat.pow_le_pow_right hp (show 1≤6 by omega)
  have hp₂₆ : P^2≤P^6 := Nat.pow_le_pow_right hp (by omega)
  calc
    _ ≤ n*(2*(n*(6*((t+1)*((2*n*n+1)*L)+t*(n+1))+14))+2) := hh
    _ ≤ P*(2*(P*(6*(4*P^4)+14))+2) := by gcongr <;> omega
    _ ≤ 80*(L+1)^6 := by change _≤80*P^6; nlinarith

def loopInput (x : List Bool) : List Bool := pairBits (extractPrefix x,discardPrefix (discardPrefix x))
noncomputable def loopInput_computes : PolyComputes loopInput :=
  extractPrefix_computes.pair (discardPrefix_computes.comp discardPrefix_computes)
noncomputable def loopOp (x : List Bool) : List Bool := stepWords (loopInput x)
noncomputable def loopOp_computes : PolyComputes loopOp := by
  unfold loopOp
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=loopInput) (g:=stepWords) loopInput_computes stepWords_computes)
lemma loopOp_encode {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℚ) (w : List Bool) :
    Fold.operation loopOp (encode A) (encode F) w=encode (BirdDet.Spec.stepEntry A F) := by
  simp only [Fold.operation,loopOp,loopInput,extractPrefix_pairBits,
    discardPrefix_pairBits,stepWords_encode]
lemma fold_steps {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℚ) (ws : List (List Bool)) :
    ws.foldl (Fold.operation loopOp (encode A)) (encode F)=
      encode ((BirdDet.Spec.stepEntry A)^[ws.length] F) := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons,loopOp_encode,ih,List.length_cons,Function.iterate_succ_apply]

noncomputable def iterationInput (x : List Bool) : List Bool := Fold.pack (WordList.tail x) x x
noncomputable def iterationInput_computes : PolyComputes iterationInput :=
  Fold.pack_computes WordList.tail_computes id_computes id_computes
noncomputable def iterateWords : List Bool → List Bool :=
  (Fold.run loopOp (200*(Polynomial.X+1)^6)) ∘ iterationInput
noncomputable def iterateWords_computes : PolyComputes iterateWords :=
  iterationInput_computes.comp (Fold.run_computes loopOp_computes (200*(Polynomial.X+1)^6))
lemma iterateWords_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    iterateWords (encode A)=encode (MetricKMedianRecovery.BirdRationalIteration.iterate A (n-1)) := by
  let ws := List.ofFn (fun i=>rowEncode (A i))
  have hws : WordList.encode ws=encode A := rfl
  have hlen : ws.length=n := List.length_ofFn
  simp only [iterateWords,Function.comp_apply,iterationInput,←hws,tail_encode]
  rw [Fold.run_encode loopOp (200*(Polynomial.X+1)^6) (WordList.encode ws)
    (WordList.encode ws) ws.tail (80*((encode A).length+1)^6)]
  · rw [hws,fold_steps,←MetricKMedianRecovery.BirdRationalIteration.iterate,List.length_tail,hlen]
  · intro j
    rw [hws,fold_steps,←MetricKMedianRecovery.BirdRationalIteration.iterate]
    apply iterate_length_bound
    simp only [List.length_take,List.length_tail,hlen]
    omega
  · have ht := length_encode_drop ws 1
    rw [List.drop_one] at ht
    let L := (encode A).length
    have hS : L≤(Fold.pack (WordList.encode ws.tail) (WordList.encode ws) (WordList.encode ws)).length := by
      rw [Fold.length_pack,hws]
      omega
    have hq : 1≤L+1 := by omega
    have hp := Nat.pow_le_pow_left (Nat.add_le_add_right hS 1) 6
    have hlin : L+1≤(L+1)^6 := by simpa using Nat.pow_le_pow_right hq (show 1≤6 by omega)
    simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    change 2*(WordList.encode ws.tail).length+2*(WordList.encode ws).length+80*(L+1)^6+2≤_
    change (WordList.encode ws.tail).length≤L at ht
    rw [hws] at hp
    rw [hws]
    change 2*(WordList.encode ws.tail).length+2*L+80*(L+1)^6+2≤_
    nlinarith

noncomputable def rawDet : List Bool → List Bool := WordList.head ∘ WordList.head ∘ iterateWords
noncomputable def rawDet_computes : PolyComputes rawDet :=
  (iterateWords_computes.comp WordList.head_computes).comp WordList.head_computes
lemma rawDet_encode {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) :
    rawDet (encode A)=BinaryRational.encode (MetricKMedianRecovery.BirdRationalIteration.iterate A n 0 0) := by
  simp only [rawDet,Function.comp_apply]
  rw [iterateWords_encode,Nat.add_sub_cancel,encode,head_ofFn,rowEncode_eq,head_ofFn]

noncomputable def signOp : List Bool → List Bool :=
  BinaryRational.negWords ∘ discardPrefix ∘ discardPrefix
noncomputable def signOp_computes : PolyComputes signOp :=
  (discardPrefix_computes.comp discardPrefix_computes).comp BinaryRational.negWords_computes
lemma sign_fold (ws : List (List Bool)) (z : ℚ) :
    ws.foldl (Fold.operation signOp []) (BinaryRational.encode z)=BinaryRational.encode ((-1)^ws.length*z) := by
  induction ws generalizing z with
  | nil => simp only [List.foldl_nil,List.length_nil,pow_zero,one_mul]
  | cons w ws ih =>
    have hs : Fold.operation signOp [] (BinaryRational.encode z) w=BinaryRational.encode (-z) := by
      simp only [Fold.operation,signOp,Function.comp_apply,discardPrefix_pairBits,BinaryRational.negWords_encode]
    rw [List.foldl_cons,hs,ih,List.length_cons,pow_succ]
    congr 1
    ring

noncomputable def signRun : List Bool → List Bool := Fold.run signOp (4*Polynomial.X+4)
noncomputable def signRun_computes : PolyComputes signRun := Fold.run_computes signOp_computes (4*Polynomial.X+4)
lemma signRun_encode (ws : List (List Bool)) (z : ℚ) :
    signRun (Fold.pack (WordList.encode ws) [] (BinaryRational.encode z))=BinaryRational.encode ((-1)^ws.length*z) := by
  unfold signRun
  rw [Fold.run_encode signOp (4*Polynomial.X+4) [] (BinaryRational.encode z) ws (BinaryRational.encode z).length]
  · exact sign_fold ws z
  · intro n
    rw [sign_fold]
    have he : ((-1:ℚ)^((ws.take n).length)*z).num.natAbs=z.num.natAbs ∧
        ((-1:ℚ)^((ws.take n).length)*z).den=z.den := by
      rcases neg_one_pow_eq_or ℚ ((ws.take n).length) with h|h
      · simp only [h,one_mul,and_self]
      · simp only [h,neg_one_mul,Rat.num_neg_eq_neg_num,Int.natAbs_neg,Rat.den_neg_eq_den,and_self]
    simp only [BinaryRational.encode_length,he.1,he.2,Nat.le_refl]
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      Fold.length_pack,List.length_nil,Nat.mul_zero,Nat.add_zero]
    omega
noncomputable def determinantInput (x : List Bool) : List Bool := Fold.pack (WordList.tail x) [] (rawDet x)
noncomputable def determinantInput_computes : PolyComputes determinantInput :=
  Fold.pack_computes WordList.tail_computes (const_computes []) rawDet_computes
noncomputable def signedDet : List Bool → List Bool := signRun ∘ determinantInput
noncomputable def signedDet_computes : PolyComputes signedDet := determinantInput_computes.comp signRun_computes
noncomputable def determinantWords (x : List Bool) : List Bool :=
  if x=[] then BinaryRational.encode 1 else signedDet x
noncomputable def determinantWords_computes : PolyComputes determinantWords := by
  have hh := isEmpty_computes.cond (const_computes (BinaryRational.encode 1)) signedDet_computes
  unfold determinantWords
  simpa only [decide_eq_true_eq] using hh
lemma determinantWords_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    determinantWords (encode A)=BinaryRational.encode A.det := by
  rw [←MetricKMedianRecovery.BirdRationalIteration.determinant_eq]
  cases n with
  | zero => rfl
  | succ n =>
    have hne : encode A≠[] := by
      have hh := dimension_bound A
      intro he
      rw [he,List.length_nil] at hh
      omega
    rw [determinantWords,if_neg hne]
    simp only [signedDet,Function.comp_apply,determinantInput,rawDet_encode]
    rw [encode,tail_encode,signRun_encode,List.length_tail,List.length_ofFn,Nat.add_sub_cancel]
    rfl
end RationalMatrix
end MetricKMedianRecovery.BitMachine

end OAI

#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.rightRowOp_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mulInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mulInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mulWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mulWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mulWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.diagInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.diagInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.diagAt
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.diagAt_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.diagAt_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.contextMatrix
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.contextIndex
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.contextMatrix_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.contextIndex_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiagInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiagInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiagValue
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiagValue_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiagOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiagOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiagOp_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiagMapInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiagMapInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiagMap
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiagMap_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiag
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiag_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tailDiag_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.negDiag
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.negDiag_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.muEntry
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.muEntry_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mu
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.muEntry_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.muRow
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.muRow_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.muRow_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.muWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.muWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.muWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mu_mul
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.stepInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.stepInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.stepWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.stepWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.stepWords_apply
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.stepInput_pair
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.stepWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.tail_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.head_ofFn
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.iterate_length_bound
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.loopInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.loopInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.loopOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.loopOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.loopOp_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.fold_steps
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.iterationInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.iterationInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.iterateWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.iterateWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.iterateWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.rawDet
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.rawDet_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.rawDet_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.signOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.signOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.sign_fold
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.signRun
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.signRun_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.signRun_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.determinantInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.determinantInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.signedDet
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.signedDet_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.determinantWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.determinantWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.determinantWords_encode
