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
import PLamp
namespace OAI
namespace MetricKMedianRecovery.PolytopeCertificate
open Matrix
open scoped BigOperators
variable {J R V : Type*} [Fintype J] [DecidableEq J] [Fintype R] [Fintype V] [DecidableEq V]

def rowDenominator (q : J → ℚ) : ℤ := ∏ i, ((q i).den:ℤ)
def rowNumerator (q : J → ℚ) (i : J) : ℤ :=
  (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den:ℤ)

omit [DecidableEq J] in
lemma rowDenominator_pos (q : J → ℚ) : 0 < rowDenominator q := by
  apply Finset.prod_pos
  intro i _
  exact_mod_cast (q i).den_pos

lemma rowNumerator_cast (q : J → ℚ) (i : J) :
    (rowNumerator q i:ℝ)=(rowDenominator q:ℝ)*(q i:ℝ) := by
  have hh : rowDenominator q = (q i).den * ∏ j ∈ Finset.univ.erase i, ((q j).den:ℤ) :=
    (Finset.mul_prod_erase Finset.univ (fun j => ((q j).den:ℤ)) (Finset.mem_univ i)).symm
  rw [hh,Rat.cast_def]
  unfold rowNumerator
  push_cast
  have hn : ((q i).den:ℝ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  field_simp; ring

end MetricKMedianRecovery.PolytopeCertificate
namespace MetricKMedianRecovery.Ellipsoid
open Matrix PolytopeCertificate RationalLinearFeasibility
open scoped BigOperators

def rowEntries {n : ℕ} (q : Row n) : Option (Fin n) → ℚ := Option.elim' q.bound q.coeff

def clearedMatrix {n : ℕ} (rows : List (Row n)) : Matrix (Fin rows.length) (Fin n) ℤ :=
  fun r j => rowNumerator (rowEntries rows[r]) (some j)

def clearedBounds {n : ℕ} (rows : List (Row n)) : Fin rows.length → ℤ :=
  fun r => rowNumerator (rowEntries rows[r]) none

lemma clearRow_holds {n : ℕ} (q : Row n) (x : Fin n → ℝ) :
    (∑ j, (rowNumerator (rowEntries q) (some j):ℝ)*x j)≤
      (rowNumerator (rowEntries q) none:ℝ) ↔ q.RealHolds x := by
  simp only [rowNumerator_cast,mul_assoc,←Finset.mul_sum]
  have hp : (0:ℝ)<(rowDenominator (rowEntries q):ℝ) := by exact_mod_cast rowDenominator_pos (rowEntries q)
  exact ⟨fun h => le_of_mul_le_mul_left h hp, fun h => mul_le_mul_of_nonneg_left h hp.le⟩

lemma clearedRows_holds {n : ℕ} (rows : List (Row n)) (x : Fin n → ℝ) :
    (∀ r, (∑ j, (clearedMatrix rows r j:ℝ)*x j)≤(clearedBounds rows r:ℝ)) ↔
      ∀ q∈rows, q.RealHolds x := by
  simp only [clearedMatrix,clearedBounds,clearRow_holds]
  constructor
  · intro h q hq
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hq
    have hh : rows[i].RealHolds x := h ⟨i,hi⟩
    rwa [he] at hh
  · intro h i
    exact h _ (List.getElem_mem _)

def boundedRationalDecide {n : ℕ} (rows : List (Row n)) (B : ℕ) : Bool :=
  boundedIntegerDecide (clearedMatrix rows) (clearedBounds rows) B

theorem boundedRationalDecide_correct {n : ℕ} (rows : List (Row n)) (B : ℕ) :
    boundedRationalDecide rows B=true ↔
      ∃ x : Fin n → ℝ, (∀ q∈rows, q.RealHolds x) ∧ (∀ j, |x j|≤(B:ℝ)) := by
  rw [boundedRationalDecide,boundedIntegerDecide_correct]
  exact exists_congr (fun x => and_congr_left (fun _ => clearedRows_holds rows x))

end MetricKMedianRecovery.Ellipsoid

end OAI
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix RationalLinearFeasibility PolytopeCertificate
open scoped BigOperators

lemma reverseRow_holds {n : ℕ} (q : Row n) (x : Fin n → ℝ) :
    (reverseRow q).RealHolds x ↔ (q.bound:ℝ)≤q.realValue x := by
  simp [reverseRow,Row.RealHolds,Row.realValue,Finset.sum_neg_distrib]

def faceRows {n : ℕ} (rows picked : List (Row n)) : List (Row n) :=
  rows ++ picked ++ picked.map reverseRow

noncomputable def Face {n : ℕ} (rows picked : List (Row n)) (B : ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ q∈rows, q.RealHolds x) ∧ (∀ q∈picked, q.realValue x=(q.bound:ℝ)) ∧
    (∀ j, |x j|≤(B:ℝ))

lemma faceRows_holds {n : ℕ} (rows picked : List (Row n)) (x : Fin n → ℝ) :
    (∀ q∈faceRows rows picked, q.RealHolds x) ↔
      (∀ q∈rows, q.RealHolds x) ∧ (∀ q∈picked, q.realValue x=(q.bound:ℝ)) := by
  constructor
  · intro h
    refine ⟨fun q hq => h q (List.mem_append_left _ (List.mem_append_left _ hq)),?_⟩
    intro q hq
    have hp := h q (List.mem_append_left _ (List.mem_append_right _ hq))
    have hm := h (reverseRow q) (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
    exact le_antisymm hp ((reverseRow_holds _ _).mp hm)
  · rintro ⟨ha,hp⟩ q hq
    rcases List.mem_append.mp hq with hq|hq
    · rcases List.mem_append.mp hq with hq|hq
      · exact ha q hq
      · exact (hp q hq).le
    · obtain ⟨p,hp0,he⟩ := List.mem_map.mp hq
      subst q
      exact (reverseRow_holds _ _).mpr (hp p hp0).ge

lemma decide_face {n : ℕ} (rows picked : List (Row n)) (B : ℕ) :
    boundedRationalDecide (faceRows rows picked) B=true ↔ ∃ x, Face rows picked B x := by
  rw [boundedRationalDecide_correct]
  apply exists_congr
  intro x
  rw [faceRows_holds]
  exact and_assoc

lemma Face.of_subset {n : ℕ} {rows picked more : List (Row n)} {B : ℕ} {x : Fin n → ℝ}
    (hx : Face rows more B x) (hp : picked ⊆ more) : Face rows picked B x :=
  ⟨hx.1,fun q hq => hx.2.1 q (hp hq),hx.2.2⟩

lemma Face.cons {n : ℕ} {rows picked : List (Row n)} {B : ℕ} {x : Fin n → ℝ}
    (hx : Face rows picked B x) (q : Row n) (hq : q.realValue x=(q.bound:ℝ)) :
    Face rows (q::picked) B x := by
  refine ⟨hx.1,?_,hx.2.2⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact hq
  · exact hx.2.1 p hp

def selectFace {n : ℕ} (rows : List (Row n)) (B : ℕ) :
    List (Row n) → List (Row n) → List (Row n)
  | [], picked => picked
  | q::todo, picked =>
    if boundedRationalDecide (faceRows rows (q::picked)) B then
      selectFace rows B todo (q::picked)
    else selectFace rows B todo picked

lemma selectFace_spec {n : ℕ} (rows : List (Row n)) (B : ℕ)
    (todo picked : List (Row n)) (hfeas : ∃ x, Face rows picked B x) :
    picked ⊆ selectFace rows B todo picked ∧
    (∃ x, Face rows (selectFace rows B todo picked) B x) ∧
    (∀ x, Face rows (selectFace rows B todo picked) B x → ∀ q∈todo,
      q.realValue x=(q.bound:ℝ) → q∈selectFace rows B todo picked) := by
  induction todo generalizing picked with
  | nil => exact ⟨List.Subset.refl _,hfeas,by simp⟩
  | cons q todo ih =>
    unfold selectFace
    by_cases hd : boundedRationalDecide (faceRows rows (q::picked)) B=true
    · rw [if_pos hd]
      obtain ⟨hs,hf,ha⟩ := ih (q::picked) ((decide_face _ _ _).mp hd)
      refine ⟨List.Subset.trans (List.subset_cons_self q picked) hs,hf,?_⟩
      intro x hx r hr he
      rcases List.mem_cons.mp hr with rfl|hr
      · exact hs (List.mem_cons_self)
      · exact ha x hx r hr he
    · rw [if_neg hd]
      obtain ⟨hs,hf,ha⟩ := ih picked hfeas
      refine ⟨hs,hf,?_⟩
      intro x hx r hr he
      rcases List.mem_cons.mp hr with rfl|hr
      · exact (hd ((decide_face _ _ _).mpr ⟨x,(hx.of_subset hs).cons r he⟩)).elim
      · exact ha x hx r hr he

lemma selectFace_length {n : ℕ} (rows : List (Row n)) (B : ℕ)
    (todo picked : List (Row n)) :
    (selectFace rows B todo picked).length≤todo.length+picked.length := by
  induction todo generalizing picked with
  | nil => simp [selectFace]
  | cons q todo ih =>
    unfold selectFace
    split
    · have hh := ih (q::picked)
      simp only [List.length_cons] at hh ⊢
      omega
    · have hh := ih picked
      simp only [List.length_cons]
      omega

end MetricKMedianRecovery.Ellipsoid

end OAI
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix RationalLinearFeasibility PolytopeCertificate
open scoped BigOperators

def coordinateRow {n : ℕ} (i : Fin n) (c b : ℚ) : Row n :=
  ⟨fun j => if j=i then c else 0,b⟩

lemma coordinateRow_value {n : ℕ} (i : Fin n) (c b : ℚ) (x : Fin n → ℝ) :
    (coordinateRow i c b).realValue x=(c:ℝ)*x i := by
  simp [coordinateRow,Row.realValue,apply_ite]

def boxRows (n B : ℕ) : List (Row n) :=
  List.ofFn (fun i => coordinateRow i 1 B) ++ List.ofFn (fun i => coordinateRow i (-1) B)

lemma boxRows_holds {n B : ℕ} (x : Fin n → ℝ) :
    (∀ q∈boxRows n B, q.RealHolds x) ↔ ∀ j, |x j|≤(B:ℝ) := by
  have he (i : Fin n) (c : ℚ) : (coordinateRow i c B).RealHolds x ↔ (c:ℝ)*x i≤(B:ℝ) := by
    change (coordinateRow i c B).realValue x≤((B:ℚ):ℝ) ↔ _
    rw [coordinateRow_value,Rat.cast_natCast]
  simp only [boxRows,List.forall_mem_append,List.forall_mem_ofFn_iff,he]
  constructor
  · rintro ⟨hp,hm⟩ j
    have hpj : x j≤(B:ℝ) := by simpa using hp j
    have hmj : -x j≤(B:ℝ) := by simpa using hm j
    exact abs_le.mpr ⟨by linarith,hpj⟩
  · intro h
    constructor
    · intro j
      simpa using (abs_le.mp (h j)).2
    · intro j
      have hh := (abs_le.mp (h j)).1
      simpa using (show -x j≤(B:ℝ) by linarith)

def withBox {n : ℕ} (rows : List (Row n)) (B : ℕ) := rows++boxRows n B

def finalFace {n : ℕ} (rows : List (Row n)) (B : ℕ) : List (Row n) :=
  selectFace (withBox rows B) B (withBox rows B) []

def rowMatrix {n : ℕ} (rows : List (Row n)) : Matrix (Fin rows.length) (Fin n) ℚ :=
  fun i j => rows[i].coeff j

def rowBounds {n : ℕ} (rows : List (Row n)) : Fin rows.length → ℚ :=
  fun i => rows[i].bound

lemma rowMatrix_region {n : ℕ} (rows : List (Row n)) (x : Fin n → ℝ) :
    x∈region (fun i j => (rowMatrix rows i j:ℝ)) (fun i => (rowBounds rows i:ℝ)) ↔
      ∀ q∈rows, q.RealHolds x := by
  constructor
  · intro h q hq
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hq
    have hh : rows[i].RealHolds x := h ⟨i,hi⟩
    rwa [he] at hh
  · intro h i
    exact h _ (List.getElem_mem _)

lemma finalFace_feasible {n : ℕ} (rows : List (Row n)) (B : ℕ)
    (hfeas : ∃ x : Fin n → ℝ, (∀ q∈rows,q.RealHolds x) ∧ (∀ j,|x j|≤(B:ℝ))) :
    ∃ x, Face (withBox rows B) (finalFace rows B) B x := by
  apply (selectFace_spec (withBox rows B) B (withBox rows B) [] ?_).2.1
  obtain ⟨x,hx,hb⟩ := hfeas
  refine ⟨x,⟨?_,by simp,hb⟩⟩
  exact List.forall_mem_append.mpr ⟨hx,(boxRows_holds x).mpr hb⟩

theorem finalFace_kernel {n : ℕ} (rows : List (Row n)) (B : ℕ)
    (hfeas : ∃ x : Fin n → ℝ, (∀ q∈rows,q.RealHolds x) ∧ (∀ j,|x j|≤(B:ℝ)))
    (u : Fin n → ℝ) (hu : ∀ q∈finalFace rows B, ∑ j, (q.coeff j:ℝ)*u j=0) : u=0 := by
  let base := withBox rows B
  let picked := finalFace rows B
  let all := faceRows base picked
  obtain ⟨x0,hx0⟩ := finalFace_feasible rows B hfeas
  have hbox (x : Fin n → ℝ) (hx : ∀ q∈all, q.RealHolds x) : ∀ j, |x j|≤(B:ℝ) := by
    have hh := (faceRows_holds base picked x).mp hx
    exact (boxRows_holds x).mp (fun q hq => hh.1 q (List.mem_append_right _ hq))
  obtain ⟨x,hx,hker⟩ := bounded_extreme (fun i j => (rowMatrix all i j:ℝ))
    (fun i => (rowBounds all i:ℝ)) B
    ⟨x0,(rowMatrix_region all x0).mpr ((faceRows_holds base picked x0).mpr ⟨hx0.1,hx0.2.1⟩)⟩
    (fun x hx j => abs_le.mp (hbox x ((rowMatrix_region all x).mp hx) j))
  have hxp : Face base picked B x := by
    have hh := (rowMatrix_region all x).mp hx
    have hf := (faceRows_holds base picked x).mp hh
    exact ⟨hf.1,hf.2,hbox x hh⟩
  have hf0 : ∃ y, Face base [] B y := ⟨x0,⟨hx0.1,by simp,hx0.2.2⟩⟩
  have hactive := (selectFace_spec base B base [] hf0).2.2 x hxp
  apply hker u
  intro i hi
  have hm : all[i]∈all := List.getElem_mem _
  change all[i].realValue x=(all[i].bound:ℝ) at hi
  change (∑ j, (all[i].coeff j:ℝ)*u j)=0
  rcases List.mem_append.mp hm with hm|hm
  · rcases List.mem_append.mp hm with hm|hm
    · exact hu _ (hactive _ hm hi)
    · exact hu _ hm
  · obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
    rw [←he]
    simp only [reverseRow,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib,hu q hq,neg_zero]

end MetricKMedianRecovery.Ellipsoid
end OAI
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix RationalLinearFeasibility PolytopeCertificate
open scoped BigOperators

lemma finalFace_injective {n : ℕ} (rows : List (Row n)) (B : ℕ)
    (hfeas : ∃ x : Fin n → ℝ, (∀ q∈rows,q.RealHolds x) ∧ (∀ j,|x j|≤(B:ℝ))) :
    Function.Injective (fun u : Fin n → ℝ =>
      (fun i j => (rowMatrix (finalFace rows B) i j:ℝ)) *ᵥ u) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply finalFace_kernel rows B hfeas
  intro q hq
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hq
  have hh := congrFun huv ⟨i,hi⟩
  change (∑ j, ((finalFace rows B)[i].coeff j:ℝ)*u j)=
    (∑ j, ((finalFace rows B)[i].coeff j:ℝ)*v j) at hh
  rw [he] at hh
  simpa only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] using hh

lemma finalFace_rat_injective {n : ℕ} (rows : List (Row n)) (B : ℕ)
    (hfeas : ∃ x : Fin n → ℝ, (∀ q∈rows,q.RealHolds x) ∧ (∀ j,|x j|≤(B:ℝ))) :
    Function.Injective (rowMatrix (finalFace rows B)).mulVec := by
  intro u v huv
  have he := finalFace_injective rows B hfeas (a₁:=fun j => (u j:ℝ)) (a₂:=fun j => (v j:ℝ)) ?_
  · funext j
    exact_mod_cast congrFun he j
  · ext i
    have hh := congrFun huv i
    change (∑ j, (rowMatrix (finalFace rows B) i j:ℝ)*(u j:ℝ))=
      (∑ j, (rowMatrix (finalFace rows B) i j:ℝ)*(v j:ℝ))
    exact_mod_cast hh

end MetricKMedianRecovery.Ellipsoid
end OAI
namespace OAI

namespace MetricKMedianRecovery.BitMachine

namespace BinaryClearRow
open WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid PolytopeCertificate
open WordList RationalMatrix

def entries (x : List Bool) : List Bool := cons (discardPrefix x) (extractPrefix x)
noncomputable def entries_computes : PolyComputes entries := cons_computes discardPrefix_computes extractPrefix_computes
lemma entries_row {n : ℕ} (r : Row n) :
    entries (BinaryRow.encode r)=RationalArray.encode (r.bound::List.ofFn r.coeff) := by
  simp only [entries,BinaryRow.encode,extractPrefix_pairBits,discardPrefix_pairBits,RationalArray.encode,
    List.map_cons,WordList.encode,rowEncode]
def denOp : List Bool → List Bool := BinaryRational.denominator ∘ discardPrefix
noncomputable def denOp_computes : PolyComputes denOp := discardPrefix_computes.comp BinaryRational.denominator_computes
noncomputable def denominators (x : List Bool) : List Bool := mapWith denOp (pairBits ([],entries x))
noncomputable def denominators_computes : PolyComputes denominators := by
  unfold denominators
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits ([],entries input)) (g:=mapWith denOp)
      ((const_computes []).pair entries_computes) (mapWith_computes denOp_computes))
lemma denominators_row {n : ℕ} (r : Row n) : denominators (BinaryRow.encode r)=
    NaturalArray.encode ((r.bound::List.ofFn r.coeff).map Rat.den) := by
  simp only [denominators,entries_row,RationalArray.encode,mapWith_encode,List.map_map,Function.comp_def,
    denOp,discardPrefix_pairBits,BinaryRational.denominator_encode,NaturalArray.encode]
noncomputable def denominator : List Bool → List Bool := NaturalArray.productWords ∘ denominators
noncomputable def denominator_computes : PolyComputes denominator := denominators_computes.comp NaturalArray.productWords_computes

def rowD {n : ℕ} (r : Row n) : ℕ := r.bound.den*∏ i, (r.coeff i).den
lemma denominator_row {n : ℕ} (r : Row n) : denominator (BinaryRow.encode r)=(rowD r).bits := by
  simp only [denominator,Function.comp_apply,denominators_row,NaturalArray.productWords_encode,
    List.map_cons,List.prod_cons,List.map_ofFn,List.prod_ofFn,rowD,Function.comp_def]
lemma rowD_cast {n : ℕ} (r : Row n) : (rowD r:ℚ)=(rowDenominator (rowEntries r):ℚ) := by
  simp [rowD,rowDenominator,Fintype.prod_option,rowEntries]
lemma rowNumerator_rat {J : Type*} [Fintype J] [DecidableEq J] (q : J → ℚ) (i : J) :
    (rowNumerator q i:ℚ)=(rowDenominator q:ℚ)*q i := by
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  exact rowNumerator_cast q i
lemma scale_coeff {n : ℕ} (r : Row n) (i : Fin n) :
    (rowD r:ℚ)*r.coeff i=(rowNumerator (rowEntries r) (some i):ℚ) := by
  rw [rowD_cast,rowNumerator_rat]
  rfl
lemma scale_bound {n : ℕ} (r : Row n) :
    (rowD r:ℚ)*r.bound=(rowNumerator (rowEntries r) none:ℚ) := by
  rw [rowD_cast,rowNumerator_rat]
  rfl
noncomputable def scalar (x : List Bool) : List Bool := BinaryRational.encode (value (denominator x):ℚ)
noncomputable def scalar_computes : PolyComputes scalar := RatOps.nat denominator_computes
noncomputable def coeffWords (x : List Bool) : List Bool := mapWith BinaryRational.mulWords (pairBits (scalar x,extractPrefix x))
noncomputable def coeffWords_computes : PolyComputes coeffWords := by
  unfold coeffWords
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits (scalar input,extractPrefix input))
      (g:=mapWith BinaryRational.mulWords)
      (scalar_computes.pair extractPrefix_computes) (mapWith_computes BinaryRational.mulWords_computes))
lemma coeffWords_row {n : ℕ} (r : Row n) : coeffWords (BinaryRow.encode r)=
    rowEncode (fun i=>(rowNumerator (rowEntries r) (some i):ℚ)) := by
  rw [coeffWords,scalar,denominator_row]
  simp only [value_bits,BinaryRow.encode,extractPrefix_pairBits,
    rowEncode_eq,mapWith_ofFn,BinaryRational.mulWords_pair,scale_coeff]
noncomputable def boundWords (x : List Bool) : List Bool := BinaryRational.encode
  ((value (denominator x):ℚ)*BinaryRational.decode (discardPrefix x))
noncomputable def boundWords_computes : PolyComputes boundWords :=
  RatOps.mul (RatOps.nat denominator_computes) (RatOps.ofWords discardPrefix_computes)
lemma boundWords_row {n : ℕ} (r : Row n) : boundWords (BinaryRow.encode r)=
    BinaryRational.encode (rowNumerator (rowEntries r) none:ℚ) := by
  rw [boundWords,denominator_row]
  simp only [value_bits,BinaryRow.encode,discardPrefix_pairBits,
    BinaryRational.decode_encode,scale_bound]
noncomputable def run (x : List Bool) : List Bool := pairBits (coeffWords x,boundWords x)
noncomputable def run_computes : PolyComputes run := coeffWords_computes.pair boundWords_computes
lemma run_row {n : ℕ} (r : Row n) : run (BinaryRow.encode r)=BinaryRow.encode
    (integerRow (fun i=>rowNumerator (rowEntries r) (some i)) (rowNumerator (rowEntries r) none)) := by
  rw [run,coeffWords_row,boundWords_row]
  rfl
end BinaryClearRow
namespace BinaryRationalDecision
open WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid
open WordList

def pack {n : ℕ} (rs : List (Row n)) (B : ℕ) : List Bool :=
  pairBits (List.replicate n true,pairBits (List.replicate rs.length true,
    pairBits (B.bits,BinaryRow.rowsEncode rs)))
def first : List Bool → List Bool := extractPrefix
def rest₁ : List Bool → List Bool := discardPrefix
def second : List Bool → List Bool := extractPrefix ∘ rest₁
def rest₂ : List Bool → List Bool := discardPrefix ∘ rest₁
def bound : List Bool → List Bool := extractPrefix ∘ rest₂
def rows : List Bool → List Bool := discardPrefix ∘ rest₂
noncomputable def first_computes : PolyComputes first := extractPrefix_computes
noncomputable def rest₁_computes : PolyComputes rest₁ := discardPrefix_computes
noncomputable def second_computes : PolyComputes second := rest₁_computes.comp extractPrefix_computes
noncomputable def rest₂_computes : PolyComputes rest₂ := rest₁_computes.comp discardPrefix_computes
noncomputable def bound_computes : PolyComputes bound := rest₂_computes.comp extractPrefix_computes
noncomputable def rows_computes : PolyComputes rows := rest₂_computes.comp discardPrefix_computes
lemma projections_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) :
    first (pack rs B)=List.replicate n true ∧ second (pack rs B)=List.replicate rs.length true ∧
    bound (pack rs B)=B.bits ∧ rows (pack rs B)=BinaryRow.rowsEncode rs := by
  simp only [pack,first,second,rest₁,rest₂,bound,rows,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,and_self]
noncomputable def clearOp : List Bool → List Bool := BinaryClearRow.run ∘ discardPrefix
noncomputable def clearOp_computes : PolyComputes clearOp := discardPrefix_computes.comp BinaryClearRow.run_computes
noncomputable def clearedRows (x : List Bool) : List Bool := mapWith clearOp (pairBits ([],rows x))
noncomputable def clearedRows_computes : PolyComputes clearedRows := by
  unfold clearedRows
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits ([],rows input)) (g:=mapWith clearOp)
      ((const_computes []).pair rows_computes) (mapWith_computes clearOp_computes))
lemma clearedRows_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) :
    clearedRows (pack rs B)=BinaryRow.rowsEncode (List.ofFn (fun r=>integerRow (clearedMatrix rs r) (clearedBounds rs r))) := by
  simp only [clearedRows,(projections_pack rs B).2.2.2,BinaryRow.rowsEncode,mapWith_encode,List.map_map,
    Function.comp_def,clearOp,discardPrefix_pairBits,BinaryClearRow.run_row,clearedBounds]
  congr 1
  rw [List.map_ofFn,Function.comp_def]
  exact (List.ofFn_getElem_eq_map rs _).symm
noncomputable def prepared (x : List Bool) : List Bool :=
  pairBits (first x,pairBits (second x,pairBits (bound x,clearedRows x)))
noncomputable def prepared_computes : PolyComputes prepared :=
  first_computes.pair (second_computes.pair (bound_computes.pair clearedRows_computes))
lemma prepared_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) :
    prepared (pack rs B)=BinaryBoundedDecision.pack (clearedMatrix rs) (clearedBounds rs) B := by
  simp only [prepared,(projections_pack rs B).1,(projections_pack rs B).2.1,
    (projections_pack rs B).2.2.1,clearedRows_pack,BinaryBoundedDecision.pack]
noncomputable def run : List Bool → List Bool := BinaryBoundedDecision.run ∘ prepared
noncomputable def run_computes : PolyComputes run := prepared_computes.comp BinaryBoundedDecision.run_computes
lemma run_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) : run (pack rs B)=[boundedRationalDecide rs B] := by
  rw [run,Function.comp_apply,prepared_pack,BinaryBoundedDecision.run_pack]
  rfl
lemma run_correct {n : ℕ} (rs : List (Row n)) (B : ℕ) :
    run (pack rs B)=[true] ↔
      ∃ x : Fin n → ℝ, (∀ r∈rs, r.RealHolds x) ∧ (∀ j, |x j|≤(B:ℝ)) := by
  rw [run_pack]
  simpa only [List.cons.injEq,and_true] using boundedRationalDecide_correct rs B

structure System where
  dimension : ℕ
  constraints : List (Row dimension)
  boxBound : ℕ

def System.bits (p : System) : List Bool := pack p.constraints p.boxBound
def System.answer (p : System) : Bool := boundedRationalDecide p.constraints p.boxBound
noncomputable def computation : Turing.TapePoly System.bits (fun b:Bool=>[b]) System.answer :=
  run_computes.reencode _ _ (fun p=>run_pack p.constraints p.boxBound)
end BinaryRationalDecision
end MetricKMedianRecovery.BitMachine

end OAI
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid
namespace BinaryFace
open WordList
noncomputable def reverseOp : List Bool → List Bool := reverse ∘ discardPrefix
noncomputable def reverseOp_computes : PolyComputes reverseOp := discardPrefix_computes.comp reverse_computes
noncomputable def reverseRows (x : List Bool) : List Bool := mapWith reverseOp (pairBits ([],x))
noncomputable def reverseRows_computes : PolyComputes reverseRows := by
  unfold reverseRows
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits ([],input)) (g:=mapWith reverseOp)
      ((const_computes []).pair id_computes) (mapWith_computes reverseOp_computes))
lemma reverseRows_encode {n : ℕ} (qs : List (Row n)) :
    reverseRows (BinaryRow.rowsEncode qs)=BinaryRow.rowsEncode (qs.map reverseRow) := by
  simp only [reverseRows,BinaryRow.rowsEncode,mapWith_encode,List.map_map,Function.comp_def,
    reverseOp,discardPrefix_pairBits,reverse_encode]
noncomputable def proposed (x : List Bool) : List Bool := cons (Find.item x) (Find.accum x)
noncomputable def proposed_computes : PolyComputes proposed := cons_computes Find.item_computes Find.accum_computes
noncomputable def faceWords (x : List Bool) : List Bool :=
  BinaryRationalDecision.rows (Find.context x)++proposed x++reverseRows (proposed x)
noncomputable def faceWords_computes : PolyComputes faceWords := by
  unfold faceWords
  simpa only [Function.comp_def] using
    (PolyComputes.append
      (f:=fun input=>(BinaryRationalDecision.rows ∘ Find.context) input++proposed input)
      (g:=reverseRows ∘ proposed)
      ((Find.context_computes.comp BinaryRationalDecision.rows_computes).append proposed_computes)
      (PolyComputes.comp (f:=proposed) (g:=reverseRows) proposed_computes reverseRows_computes))
lemma faceWords_pack {n : ℕ} (rows picked : List (Row n)) (B : ℕ) (q : Row n) :
    faceWords (pairBits (BinaryRationalDecision.pack rows B,pairBits (BinaryRow.encode q,BinaryRow.rowsEncode picked)))=
      BinaryRow.rowsEncode (faceRows rows (q::picked)) := by
  simp only [faceWords,Find.context,Find.item,Find.accum,Function.comp_apply,proposed,
    extractPrefix_pairBits,discardPrefix_pairBits,(BinaryRationalDecision.projections_pack rows B).2.2.2]
  change BinaryRow.rowsEncode rows++BinaryRow.rowsEncode (q::picked)++reverseRows (BinaryRow.rowsEncode (q::picked))=_
  rw [reverseRows_encode]
  simp only [faceRows,BinaryRow.rowsEncode,List.map_append,encode_append]
noncomputable def decisionInput (x : List Bool) : List Bool :=
  pairBits (BinaryRationalDecision.first (Find.context x),pairBits (Count.run (faceWords x),
    pairBits (BinaryRationalDecision.bound (Find.context x),faceWords x)))
noncomputable def decisionInput_computes : PolyComputes decisionInput :=
  (Find.context_computes.comp BinaryRationalDecision.first_computes).pair
    ((faceWords_computes.comp Count.run_computes).pair
      ((Find.context_computes.comp BinaryRationalDecision.bound_computes).pair faceWords_computes))
lemma decisionInput_pack {n : ℕ} (rows picked : List (Row n)) (B : ℕ) (q : Row n) :
    decisionInput (pairBits (BinaryRationalDecision.pack rows B,pairBits (BinaryRow.encode q,BinaryRow.rowsEncode picked)))=
      BinaryRationalDecision.pack (faceRows rows (q::picked)) B := by
  simp only [decisionInput,Find.context,extractPrefix_pairBits,
    (BinaryRationalDecision.projections_pack rows B).1,(BinaryRationalDecision.projections_pack rows B).2.2.1,
    faceWords_pack]
  simp only [BinaryRow.rowsEncode,Count.run_encode,List.length_map,BinaryRationalDecision.pack]
noncomputable def decision : List Bool → List Bool := BinaryRationalDecision.run ∘ decisionInput
noncomputable def decision_computes : PolyComputes decision := decisionInput_computes.comp BinaryRationalDecision.run_computes
noncomputable def op (x : List Bool) : List Bool := if (decision x).head?.getD false then proposed x else Find.accum x
noncomputable def op_computes : PolyComputes op :=
  (decision_computes.comp MetricKMedianRecovery.BitMachine.head_computes).cond proposed_computes Find.accum_computes
lemma operation_pack {n : ℕ} (rows picked : List (Row n)) (B : ℕ) (q : Row n) :
    Fold.operation op (BinaryRationalDecision.pack rows B) (BinaryRow.rowsEncode picked) (BinaryRow.encode q)=
      BinaryRow.rowsEncode (if boundedRationalDecide (faceRows rows (q::picked)) B then q::picked else picked) := by
  simp only [Fold.operation,op,decision,Function.comp_apply,decisionInput_pack,BinaryRationalDecision.run_pack,
    List.head?_cons,Option.getD_some,proposed,Find.item,Find.accum,extractPrefix_pairBits,discardPrefix_pairBits]
  split <;> rfl
lemma fold_op {n : ℕ} (rows todo picked : List (Row n)) (B : ℕ) :
    (todo.map BinaryRow.encode).foldl (Fold.operation op (BinaryRationalDecision.pack rows B)) (BinaryRow.rowsEncode picked)=
      BinaryRow.rowsEncode (selectFace rows B todo picked) := by
  induction todo generalizing picked with
  | nil => rfl
  | cons q todo ih =>
    rw [List.map_cons,List.foldl_cons,operation_pack]
    unfold selectFace
    split <;> exact ih _
lemma length_selectFace {n : ℕ} (rows todo picked : List (Row n)) (B : ℕ) :
    (BinaryRow.rowsEncode (selectFace rows B todo picked)).length≤
      (BinaryRow.rowsEncode todo).length+(BinaryRow.rowsEncode picked).length := by
  induction todo generalizing picked with
  | nil => simp only [selectFace,BinaryRow.rowsEncode,List.map_nil,encode,List.length_nil,Nat.zero_add,Nat.le_refl]
  | cons q todo ih =>
    unfold selectFace
    split
    · have hh := ih (q::picked)
      simp only [BinaryRow.rowsEncode,List.map_cons,encode,length_cons] at hh ⊢
      omega
    · have hh := ih picked
      simp only [BinaryRow.rowsEncode,List.map_cons,encode,length_cons] at hh ⊢
      omega
noncomputable def run : List Bool → List Bool := Fold.run op (4*Polynomial.X+4)
noncomputable def run_computes : PolyComputes run := Fold.run_computes op_computes (4*Polynomial.X+4)
lemma run_pack {n : ℕ} (rows todo picked : List (Row n)) (B : ℕ) :
    run (Fold.pack (BinaryRow.rowsEncode todo) (BinaryRationalDecision.pack rows B) (BinaryRow.rowsEncode picked))=
      BinaryRow.rowsEncode (selectFace rows B todo picked) := by
  unfold run
  rw [show BinaryRow.rowsEncode todo=encode (todo.map BinaryRow.encode) from rfl,
    Fold.run_encode op (4*Polynomial.X+4) (BinaryRationalDecision.pack rows B) (BinaryRow.rowsEncode picked)
      (todo.map BinaryRow.encode) ((BinaryRow.rowsEncode todo).length+(BinaryRow.rowsEncode picked).length)]
  · exact fold_op rows todo picked B
  · intro k
    rw [←List.map_take,fold_op]
    have hh := length_selectFace rows (todo.take k) picked B
    have ht := length_encode_take (todo.map BinaryRow.encode) k
    rw [←List.map_take] at ht
    exact hh.trans (Nat.add_le_add_right ht _)
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Fold.length_pack]
    change _≤4*(2*(BinaryRow.rowsEncode todo).length+2*(BinaryRationalDecision.pack rows B).length+(BinaryRow.rowsEncode picked).length+2)+4
    dsimp only [BinaryRow.rowsEncode] at *
    omega
end BinaryFace
namespace BinaryFinalFace
open WordList BinaryRationalDecision
noncomputable def shape (s : Bool) (x : List Bool) : List Bool :=
  BinaryEllipsoidInitial.run (pairBits (first x,BinaryRational.encode (if s then 1 else -1)))
noncomputable def shape_computes (s : Bool) : PolyComputes (shape s) := by
  unfold shape
  simpa only [Function.comp_def] using
    (PolyComputes.comp
      (f:=fun input=>pairBits (first input,BinaryRational.encode (if s then 1 else -1)))
      (g:=BinaryEllipsoidInitial.run)
      (first_computes.pair (const_computes (BinaryRational.encode (if s then 1 else -1))))
      BinaryEllipsoidInitial.run_computes)
lemma shape_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) (s : Bool) :
    shape s (pack rs B)=RationalMatrix.encode (fun i j : Fin n=>if j=i then (if s then 1 else -1) else 0) := by
  rw [shape,(projections_pack rs B).1]
  change BinaryEllipsoidInitial.run (BinaryEllipsoidInitial.pack n (if s then 1 else -1))=_
  rw [BinaryEllipsoidInitial.run_pack]
  congr 1
  ext i j
  simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases h : i=j
  · subst j; simp
  · simp [h,Ne.symm h]
noncomputable def box (s : Bool) (x : List Bool) : List Bool :=
  mapWith BinaryDecision.boundOp (pairBits (BinaryRational.encode (value (bound x)),shape s x))
noncomputable def box_computes (s : Bool) : PolyComputes (box s) := by
  unfold box
  simpa only [Function.comp_def] using
    (PolyComputes.comp
      (f:=fun input=>pairBits (BinaryRational.encode (value (bound input):ℚ),shape s input))
      (g:=mapWith BinaryDecision.boundOp)
      ((RatOps.nat bound_computes).pair (shape_computes s))
      (mapWith_computes BinaryDecision.boundOp_computes))
lemma box_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) (s : Bool) :
    box s (pack rs B)=BinaryRow.rowsEncode (List.ofFn (fun i : Fin n=>coordinateRow i (if s then 1 else -1) B)) := by
  simp only [box,(projections_pack rs B).2.2.1,value_bits,shape_pack,RationalMatrix.encode,
    mapWith_ofFn,BinaryDecision.boundOp_pair,BinaryRow.rowsEncode,List.map_ofFn,Function.comp_def,coordinateRow]
noncomputable def allRows (x : List Bool) : List Bool := rows x++(box true x++box false x)
noncomputable def allRows_computes : PolyComputes allRows := rows_computes.append ((box_computes true).append (box_computes false))
lemma allRows_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) :
    allRows (pack rs B)=BinaryRow.rowsEncode (withBox rs B) := by
  simp only [allRows,(projections_pack rs B).2.2.2,box_pack,withBox,boxRows,BinaryRow.rowsEncode,
    List.map_append,encode_append,Bool.false_eq_true,ite_true,ite_false]
noncomputable def context (x : List Bool) : List Bool :=
  pairBits (first x,pairBits (Count.run (allRows x),pairBits (bound x,allRows x)))
noncomputable def context_computes : PolyComputes context :=
  first_computes.pair ((allRows_computes.comp Count.run_computes).pair (bound_computes.pair allRows_computes))
lemma context_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) : context (pack rs B)=pack (withBox rs B) B := by
  simp only [context,(projections_pack rs B).1,(projections_pack rs B).2.2.1,allRows_pack]
  simp only [BinaryRow.rowsEncode,Count.run_encode,List.length_map,pack]
noncomputable def run (x : List Bool) : List Bool := BinaryFace.run (Fold.pack (allRows x) (context x) [])
noncomputable def run_computes : PolyComputes run :=
  (Fold.pack_computes allRows_computes context_computes (const_computes [])).comp BinaryFace.run_computes
lemma run_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) : run (pack rs B)=BinaryRow.rowsEncode (finalFace rs B) := by
  rw [run,allRows_pack,context_pack]
  exact BinaryFace.run_pack (withBox rs B) (withBox rs B) [] B
end BinaryFinalFace
end MetricKMedianRecovery.BitMachine

end OAI
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace RationalMatrix
open WordList
def columnOp : List Bool → List Bool := (WordList.mapWith Lookup.run) ∘ swapWords
noncomputable def columnMap_computes : PolyComputes (WordList.mapWith Lookup.run) :=
  mapWith_computes Lookup.run_computes
noncomputable def columnOp_computes : PolyComputes columnOp :=
  PolyComputes.comp (f:=swapWords) (g:=WordList.mapWith Lookup.run) swapWords_computes columnMap_computes
noncomputable def transposeMap_computes : PolyComputes (mapWith columnOp) := mapWith_computes columnOp_computes
noncomputable def rightRowOp : List Bool → List Bool := (mapWith RationalArray.dotListsWords) ∘ swapWords
noncomputable def rightRowMap_computes : PolyComputes (mapWith RationalArray.dotListsWords) :=
  mapWith_computes RationalArray.dotListsWords_computes
noncomputable def rightRowOp_computes : PolyComputes rightRowOp :=
  PolyComputes.comp (f:=swapWords) (g:=mapWith RationalArray.dotListsWords)
    swapWords_computes rightRowMap_computes
noncomputable def mulMap_computes : PolyComputes (mapWith rightRowOp) := mapWith_computes rightRowOp_computes
end RationalMatrix
end MetricKMedianRecovery.BitMachine

end OAI
namespace OAI

namespace MetricKMedianRecovery.BitMachine

section
open WordOperations BinaryArithmetic Matrix
namespace Rectangular
open WordList RationalMatrix

def encode {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : List Bool :=
  WordList.encode (List.ofFn (fun i=>rowEncode (A i)))
lemma columnOp_encode {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) :
    columnOp (pairBits (encode A,j.val.bits))=rowEncode (fun i=>A i j) := by
  simp only [columnOp,Function.comp_apply,swapWords,discardPrefix_pairBits,extractPrefix_pairBits,
    encode,mapWith_ofFn,rowEncode_eq,lookup_ofFn]
noncomputable def transpose (x : List Bool) : List Bool :=
  mapWith columnOp (pairBits (discardPrefix x,BinaryEllipsoidInitial.indices (extractPrefix x)))
noncomputable def transpose_computes : PolyComputes transpose := by
  unfold transpose
  simpa only [Function.comp_def] using
    (PolyComputes.comp
      (f:=fun input=>pairBits (discardPrefix input,BinaryEllipsoidInitial.indices (extractPrefix input)))
      (g:=mapWith columnOp)
      (discardPrefix_computes.pair (extractPrefix_computes.comp BinaryEllipsoidInitial.indices_computes))
      transposeMap_computes)
lemma transpose_encode {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    transpose (pairBits (List.replicate n true,encode A))=encode A.transpose := by
  simp only [transpose,discardPrefix_pairBits,extractPrefix_pairBits,
    BinaryEllipsoidInitial.indices_replicate,mapWith_ofFn,columnOp_encode]
  rfl
lemma rightRowOp_encode {m n : ℕ} (Bt : Matrix (Fin n) (Fin m) ℚ) (u : Fin m → ℚ) :
    rightRowOp (pairBits (encode Bt,rowEncode u))=rowEncode (fun j=>∑ i,u i*Bt j i) := by
  simp only [rightRowOp,Function.comp_apply,swapWords,extractPrefix_pairBits,discardPrefix_pairBits]
  rw [encode,mapWith_ofFn]
  change WordList.encode (List.ofFn (fun j=>RationalArray.dotListsWords (pairBits (rowEncode u,rowEncode (Bt j)))))=_
  simp only [dotListsWords_ofFn]
  exact (rowEncode_eq _).symm
lemma gram_encode {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    mapWith rightRowOp (pairBits (encode A.transpose,encode A.transpose))=RationalMatrix.encode (A.transpose*A) := by
  conv_lhs => rw [show encode A.transpose=WordList.encode (List.ofFn (fun i=>rowEncode (A.transpose i))) from rfl]
  rw [mapWith_ofFn]
  change WordList.encode (List.ofFn (fun i=>rightRowOp (pairBits (encode A.transpose,rowEncode (A.transpose i)))))=_
  simp only [rightRowOp_encode]
  rfl
lemma mulVec_encode {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℚ) :
    RationalMatrix.mulVec (pairBits (encode A,rowEncode v))=rowEncode (A *ᵥ v) := by
  simp only [RationalMatrix.mulVec,Function.comp_apply,swapWords,extractPrefix_pairBits,discardPrefix_pairBits,
    encode,mapWith_ofFn,dotRow,Function.comp_apply,swapWords,extractPrefix_pairBits,discardPrefix_pairBits,
    dotListsWords_ofFn]
  simp only [rowEncode_eq]
  rfl
end Rectangular
end

open WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid Matrix
namespace BinaryExactSolve
open WordList BinaryRationalDecision RationalMatrix
noncomputable def coeffs (x : List Bool) : List Bool := mapWith BinaryRow.coeff (pairBits ([],x))
noncomputable def coeffs_computes : PolyComputes coeffs := by
  unfold coeffs
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits ([],input)) (g:=mapWith BinaryRow.coeff)
      ((const_computes []).pair id_computes) (mapWith_computes BinaryRow.coeff_computes))
lemma coeffs_encode {n : ℕ} (qs : List (Row n)) : coeffs (BinaryRow.rowsEncode qs)=Rectangular.encode (rowMatrix qs) := by
  simp only [coeffs,BinaryRow.rowsEncode,mapWith_encode,List.map_map,Function.comp_def,
    BinaryRow.coeff,discardPrefix_pairBits,BinaryRow.encode,extractPrefix_pairBits,
    Rectangular.encode]
  congr 1
  exact (List.ofFn_getElem_eq_map qs (fun q=>rowEncode q.coeff)).symm
noncomputable def bounds (x : List Bool) : List Bool := mapWith BinaryRow.bound (pairBits ([],x))
noncomputable def bounds_computes : PolyComputes bounds := by
  unfold bounds
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits ([],input)) (g:=mapWith BinaryRow.bound)
      ((const_computes []).pair id_computes) (mapWith_computes BinaryRow.bound_computes))
lemma bounds_encode {n : ℕ} (qs : List (Row n)) : bounds (BinaryRow.rowsEncode qs)=rowEncode (rowBounds qs) := by
  simp only [bounds,BinaryRow.rowsEncode,mapWith_encode,List.map_map,Function.comp_def,
    BinaryRow.bound,discardPrefix_pairBits,BinaryRow.encode,rowEncode_eq,rowBounds]
  congr 1
  exact (List.ofFn_getElem_eq_map qs (fun q=>BinaryRational.encode q.bound)).symm
noncomputable def transposed (x : List Bool) : List Bool :=
  Rectangular.transpose (pairBits (first x,coeffs (BinaryFinalFace.run x)))
noncomputable def transposed_computes : PolyComputes transposed := by
  unfold transposed
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits (first input,(coeffs ∘ BinaryFinalFace.run) input))
      (g:=Rectangular.transpose)
      (first_computes.pair
        (PolyComputes.comp (f:=BinaryFinalFace.run) (g:=coeffs) BinaryFinalFace.run_computes coeffs_computes))
      Rectangular.transpose_computes)
lemma transposed_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) :
    transposed (pack rs B)=Rectangular.encode (rowMatrix (finalFace rs B)).transpose := by
  rw [transposed,(projections_pack rs B).1,BinaryFinalFace.run_pack,coeffs_encode,Rectangular.transpose_encode]
noncomputable def gram (x : List Bool) : List Bool := mapWith rightRowOp (pairBits (transposed x,transposed x))
noncomputable def gram_computes : PolyComputes gram := by
  unfold gram
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits (transposed input,transposed input)) (g:=mapWith rightRowOp)
      (transposed_computes.pair transposed_computes) mulMap_computes)
lemma gram_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) :
    gram (pack rs B)=RationalMatrix.encode ((rowMatrix (finalFace rs B)).transpose*rowMatrix (finalFace rs B)) := by
  rw [gram,transposed_pack,Rectangular.gram_encode]
noncomputable def rhs (x : List Bool) : List Bool :=
  RationalMatrix.mulVec (pairBits (transposed x,bounds (BinaryFinalFace.run x)))
noncomputable def rhs_computes : PolyComputes rhs := by
  unfold rhs
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits (transposed input,(bounds ∘ BinaryFinalFace.run) input))
      (g:=RationalMatrix.mulVec)
      (transposed_computes.pair
        (PolyComputes.comp (f:=BinaryFinalFace.run) (g:=bounds) BinaryFinalFace.run_computes bounds_computes))
      mulVec_computes)
lemma rhs_pack {n : ℕ} (rs : List (Row n)) (B : ℕ) :
    rhs (pack rs B)=rowEncode ((rowMatrix (finalFace rs B)).transpose *ᵥ rowBounds (finalFace rs B)) := by
  rw [rhs,transposed_pack,BinaryFinalFace.run_pack,bounds_encode,Rectangular.mulVec_encode]
end BinaryExactSolve
end MetricKMedianRecovery.BitMachine

end OAI

#print axioms OAI.MetricKMedianRecovery.PolytopeCertificate.rowDenominator
#print axioms OAI.MetricKMedianRecovery.PolytopeCertificate.rowNumerator
#print axioms OAI.MetricKMedianRecovery.PolytopeCertificate.rowDenominator_pos
#print axioms OAI.MetricKMedianRecovery.PolytopeCertificate.rowNumerator_cast
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rowEntries
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.clearedMatrix
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.clearedBounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.clearRow_holds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.clearedRows_holds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.boundedRationalDecide
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.boundedRationalDecide_correct
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.reverseRow_holds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.faceRows
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.Face
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.faceRows_holds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.decide_face
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.Face.of_subset
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.Face.cons
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.selectFace
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.selectFace_spec
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.selectFace_length
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.coordinateRow
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.coordinateRow_value
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.boxRows
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.boxRows_holds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.withBox
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.finalFace
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rowMatrix
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rowBounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rowMatrix_region
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.finalFace_feasible
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.finalFace_kernel
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.finalFace_injective
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.finalFace_rat_injective
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.entries
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.entries_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.entries_row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.denOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.denOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.denominators
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.denominators_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.denominators_row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.denominator
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.denominator_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.rowD
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.denominator_row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.rowD_cast
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.rowNumerator_rat
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.scale_coeff
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.scale_bound
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.scalar
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.scalar_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.coeffWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.coeffWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.coeffWords_row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.boundWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.boundWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.boundWords_row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryClearRow.run_row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.first
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.rest₁
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.second
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.rest₂
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.bound
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.rows
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.first_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.rest₁_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.second_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.rest₂_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.bound_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.rows_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.projections_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.clearOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.clearOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.clearedRows
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.clearedRows_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.clearedRows_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.prepared
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.prepared_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.prepared_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.run_correct
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.System
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.System.bits
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.System.answer
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRationalDecision.computation
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.reverseOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.reverseOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.reverseRows
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.reverseRows_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.reverseRows_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.proposed
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.proposed_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.faceWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.faceWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.faceWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.decisionInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.decisionInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.decisionInput_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.decision
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.decision_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.op
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.op_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.operation_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.fold_op
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.length_selectFace
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.shape
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.shape_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.shape_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.box
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.box_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.box_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.allRows
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.allRows_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.allRows_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.context
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.context_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.context_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFinalFace.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.columnOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.columnMap_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.columnOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.transposeMap_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.rightRowOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.rightRowMap_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.rightRowOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mulMap_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.Rectangular.encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.Rectangular.columnOp_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.Rectangular.transpose
#print axioms OAI.MetricKMedianRecovery.BitMachine.Rectangular.transpose_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.Rectangular.transpose_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.Rectangular.rightRowOp_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.Rectangular.gram_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.Rectangular.mulVec_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.coeffs
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.coeffs_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.coeffs_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.bounds
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.bounds_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.bounds_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.transposed
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.transposed_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.transposed_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.gram
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.gram_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.gram_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.rhs
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.rhs_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryExactSolve.rhs_pack
