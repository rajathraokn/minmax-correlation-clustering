import Polylog.BitVector

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Modules regrouped and
imports narrowed for Lean 4.37. Selection based on the previous
Astra upper bound with the local arithmetic and matrix encodings. -/

-- Source Recovery/Pack5.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open scoped Matrix
namespace BinaryEllipsoidCut
open RationalMatrix

def pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) : List Bool :=
  pairBits (n.bits,pairBits (encode H,pairBits (rowEncode a,pairBits (rowEncode c,D.bits))))
def dim : List Bool → List Bool := extractPrefix
def rest : List Bool → List Bool := discardPrefix
def shape : List Bool → List Bool := extractPrefix ∘ rest
def rest₂ : List Bool → List Bool := discardPrefix ∘ rest
def direction : List Bool → List Bool := extractPrefix ∘ rest₂
def rest₃ : List Bool → List Bool := discardPrefix ∘ rest₂
def center : List Bool → List Bool := extractPrefix ∘ rest₃
def precision : List Bool → List Bool := discardPrefix ∘ rest₃
noncomputable def dim_computes : PolyComputes dim := extractPrefix_computes
noncomputable def rest_computes : PolyComputes rest := discardPrefix_computes
noncomputable def shape_computes : PolyComputes shape := rest_computes.comp extractPrefix_computes
noncomputable def rest₂_computes : PolyComputes rest₂ := rest_computes.comp discardPrefix_computes
noncomputable def direction_computes : PolyComputes direction := rest₂_computes.comp extractPrefix_computes
noncomputable def rest₃_computes : PolyComputes rest₃ := rest₂_computes.comp discardPrefix_computes
noncomputable def center_computes : PolyComputes center := rest₃_computes.comp extractPrefix_computes
noncomputable def precision_computes : PolyComputes precision := rest₃_computes.comp discardPrefix_computes
lemma dim_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    dim (pack H a c D)=n.bits := by simp only [dim,pack,extractPrefix_pairBits]
lemma shape_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    shape (pack H a c D)=encode H := by
  simp only [shape,Function.comp_apply,rest,pack,extractPrefix_pairBits,discardPrefix_pairBits]
lemma direction_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    direction (pack H a c D)=rowEncode a := by
  simp only [direction,rest₂,Function.comp_apply,rest,pack,extractPrefix_pairBits,discardPrefix_pairBits]
lemma center_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    center (pack H a c D)=rowEncode c := by
  simp only [center,rest₃,rest₂,Function.comp_apply,rest,pack,extractPrefix_pairBits,discardPrefix_pairBits]
lemma precision_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    precision (pack H a c D)=D.bits := by
  simp only [precision,rest₃,rest₂,Function.comp_apply,rest,pack,discardPrefix_pairBits]

def haInput (x : List Bool) : List Bool := pairBits (shape x,direction x)
noncomputable def haInput_computes : PolyComputes haInput := shape_computes.pair direction_computes
noncomputable def haWords : List Bool → List Bool := mulVec ∘ haInput
noncomputable def haWords_computes : PolyComputes haWords := haInput_computes.comp mulVec_computes
noncomputable def quadWords : List Bool → List Bool := quad ∘ haInput
noncomputable def quadWords_computes : PolyComputes quadWords := haInput_computes.comp quad_computes
lemma haWords_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    haWords (pack H a c D)=rowEncode (H *ᵥ a) := by
  simp only [haWords,Function.comp_apply,haInput,shape_pack,direction_pack,mulVec_encode]
lemma quadWords_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    quadWords (pack H a c D)=BinaryRational.encode (Ellipsoid.rationalQuad H a) := by
  simp only [quadWords,Function.comp_apply,haInput,shape_pack,direction_pack,quad_encode,Ellipsoid.rationalQuad]

def dimension (x : List Bool) : ℚ := value (dim x)
noncomputable def dimension_computes : PolyComputes (fun x=>BinaryRational.encode (dimension x)) := RatOps.nat dim_computes
noncomputable def qvalue (x : List Bool) : ℚ := BinaryRational.decode (quadWords x)
noncomputable def qvalue_computes : PolyComputes (fun x=>BinaryRational.encode (qvalue x)) := RatOps.ofWords quadWords_computes

def coefA (x : List Bool) : List Bool := BinaryRational.encode (dimension x^2/(dimension x^2-1))
noncomputable def coefA_computes : PolyComputes coefA := by
  have hn := RatOps.mul dimension_computes dimension_computes
  have hh := RatOps.div hn (RatOps.sub hn (RatOps.const 1))
  change PolyComputes (fun x=>BinaryRational.encode (dimension x^2/(dimension x^2-1)))
  simpa only [pow_two] using hh
noncomputable def coefB (x : List Bool) : List Bool := BinaryRational.encode (2/((dimension x+1)*qvalue x))
noncomputable def coefB_computes : PolyComputes coefB :=
  RatOps.div (RatOps.const 2) (RatOps.mul (RatOps.add dimension_computes (RatOps.const 1)) qvalue_computes)
def coefInflate (x : List Bool) : List Bool := BinaryRational.encode (1/(1-1/(8*dimension x^2)))
noncomputable def coefInflate_computes : PolyComputes coefInflate := by
  have hn := RatOps.mul dimension_computes dimension_computes
  have hh := RatOps.div (RatOps.const 1) (RatOps.sub (RatOps.const 1)
    (RatOps.div (RatOps.const 1) (RatOps.mul (RatOps.const 8) hn)))
  change PolyComputes (fun x=>BinaryRational.encode (1/(1-1/(8*dimension x^2))))
  simpa only [pow_two] using hh

def rootPrecision (x : List Bool) : ℕ := 32*value (dim x)
noncomputable def rootPrecision_computes : PolyComputes (fun x=>(rootPrecision x).bits) := by
  have hh := NatOps.mul (const_computes (Nat.bits 32)) dim_computes
  change PolyComputes (fun x=>(32*value (dim x)).bits)
  simpa only [value_bits] using hh
noncomputable def root_computes : PolyComputes
    (fun x=>BinaryRational.encode (Ellipsoid.rationalRootUpper (rootPrecision x) (qvalue x))) :=
  RatOps.root qvalue_computes rootPrecision_computes
noncomputable def coefCenter (x : List Bool) : List Bool :=
  BinaryRational.encode (1/((dimension x+1)*Ellipsoid.rationalRootUpper (rootPrecision x) (qvalue x)))
noncomputable def coefCenter_computes : PolyComputes coefCenter :=
  RatOps.div (RatOps.const 1) (RatOps.mul (RatOps.add dimension_computes (RatOps.const 1)) root_computes)

noncomputable def scaledHaInput (x : List Bool) : List Bool := pairBits (coefCenter x,haWords x)
noncomputable def scaledHaInput_computes : PolyComputes scaledHaInput := coefCenter_computes.pair haWords_computes
noncomputable def scaledHa : List Bool → List Bool := vectorScale ∘ scaledHaInput
noncomputable def scaledHa_computes : PolyComputes scaledHa := scaledHaInput_computes.comp vectorScale_computes
noncomputable def centerInput (x : List Bool) : List Bool := pairBits (center x,scaledHa x)
noncomputable def centerInput_computes : PolyComputes centerInput := center_computes.pair scaledHa_computes
noncomputable def centerWords : List Bool → List Bool := vectorSub ∘ centerInput
noncomputable def centerWords_computes : PolyComputes centerWords := centerInput_computes.comp vectorSub_computes
lemma centerWords_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    centerWords (pack H a c D)=rowEncode (Ellipsoid.rationalStepCenter H a c) := by
  simp only [centerWords,Function.comp_apply,centerInput,center_pack,scaledHa,scaledHaInput,
    coefCenter,dimension,dim_pack,value_bits,rootPrecision,qvalue,quadWords_pack,
    BinaryRational.decode_encode,haWords_pack,vectorScale_encode,vectorSub_encode,
    Ellipsoid.rationalStepCenter,Fintype.card_fin]

noncomputable def outerInput (x : List Bool) : List Bool := pairBits (haWords x,haWords x)
noncomputable def outerInput_computes : PolyComputes outerInput := haWords_computes.pair haWords_computes
noncomputable def outerWords : List Bool → List Bool := outer ∘ outerInput
noncomputable def outerWords_computes : PolyComputes outerWords := outerInput_computes.comp outer_computes
noncomputable def scaledOuterInput (x : List Bool) : List Bool := pairBits (coefB x,outerWords x)
noncomputable def scaledOuterInput_computes : PolyComputes scaledOuterInput := coefB_computes.pair outerWords_computes
noncomputable def scaledOuter : List Bool → List Bool := matrixScale ∘ scaledOuterInput
noncomputable def scaledOuter_computes : PolyComputes scaledOuter := scaledOuterInput_computes.comp matrixScale_computes
noncomputable def differenceInput (x : List Bool) : List Bool := pairBits (shape x,scaledOuter x)
noncomputable def differenceInput_computes : PolyComputes differenceInput := shape_computes.pair scaledOuter_computes
noncomputable def difference : List Bool → List Bool := matrixSub ∘ differenceInput
noncomputable def difference_computes : PolyComputes difference := differenceInput_computes.comp matrixSub_computes
noncomputable def cutInput (x : List Bool) : List Bool := pairBits (coefA x,difference x)
noncomputable def cutInput_computes : PolyComputes cutInput := coefA_computes.pair difference_computes
noncomputable def cutWords : List Bool → List Bool := matrixScale ∘ cutInput
noncomputable def cutWords_computes : PolyComputes cutWords := cutInput_computes.comp matrixScale_computes
noncomputable def inflateInput (x : List Bool) : List Bool := pairBits (coefInflate x,cutWords x)
noncomputable def inflateInput_computes : PolyComputes inflateInput := coefInflate_computes.pair cutWords_computes
noncomputable def inflateWords : List Bool → List Bool := matrixScale ∘ inflateInput
noncomputable def inflateWords_computes : PolyComputes inflateWords := inflateInput_computes.comp matrixScale_computes
lemma inflateWords_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    inflateWords (pack H a c D)=encode (Ellipsoid.rationalInflatedShape H a) := by
  simp only [inflateWords,Function.comp_apply,inflateInput,coefInflate,dimension,dim_pack,value_bits,
    cutWords,cutInput,coefA,difference,differenceInput,shape_pack,scaledOuter,scaledOuterInput,
    coefB,qvalue,quadWords_pack,BinaryRational.decode_encode,outerWords,outerInput,haWords_pack,
    outer_encode,matrixScale_encode,matrixSub_encode,Ellipsoid.rationalInflatedShape,
    Ellipsoid.rationalCutShape,Fintype.card_fin]
end BinaryEllipsoidCut
end MetricKMedianRecovery.BitMachine

end OAI

-- Source Recovery/Pack6.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open scoped Matrix
namespace BinaryEllipsoidGrid
open RationalMatrix WordList

def pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  pairBits (n.bits,pairBits (D.bits,RationalMatrix.encode A))
def dim : List Bool → List Bool := extractPrefix
def rest : List Bool → List Bool := discardPrefix
def precision : List Bool → List Bool := extractPrefix ∘ rest
def shape : List Bool → List Bool := discardPrefix ∘ rest
noncomputable def dim_computes : PolyComputes dim := extractPrefix_computes
noncomputable def precision_computes : PolyComputes precision := discardPrefix_computes.comp extractPrefix_computes
noncomputable def shape_computes : PolyComputes shape := discardPrefix_computes.comp discardPrefix_computes
lemma dim_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : dim (pack D A)=n.bits := by
  simp only [dim,pack,extractPrefix_pairBits]
lemma precision_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : precision (pack D A)=D.bits := by
  simp only [precision,Function.comp_apply,rest,pack,extractPrefix_pairBits,discardPrefix_pairBits]
lemma shape_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : shape (pack D A)=RationalMatrix.encode A := by
  simp only [shape,Function.comp_apply,rest,pack,discardPrefix_pairBits]

def ctx : List Bool → List Bool := extractPrefix ∘ extractPrefix
def row : List Bool → List Bool := discardPrefix ∘ extractPrefix
def col : List Bool → List Bool := discardPrefix
noncomputable def ctx_computes : PolyComputes ctx := extractPrefix_computes.comp extractPrefix_computes
noncomputable def row_computes : PolyComputes row := extractPrefix_computes.comp discardPrefix_computes
noncomputable def col_computes : PolyComputes col := discardPrefix_computes

def entryInput (x : List Bool) : List Bool := pairBits (pairBits (shape (ctx x),row x),col x)
noncomputable def entryInput_computes : PolyComputes entryInput :=
  ((ctx_computes.comp shape_computes).pair row_computes).pair col_computes
def entry : List Bool → List Bool := getEntry ∘ entryInput
noncomputable def entry_computes : PolyComputes entry := entryInput_computes.comp getEntry_computes
lemma entry_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    entry (pairBits (pairBits (pack D A,i.val.bits),j.val.bits))=BinaryRational.encode (A i j) := by
  simp only [entry,Function.comp_apply,entryInput,ctx,row,col,extractPrefix_pairBits,
    discardPrefix_pairBits,shape_pack,getEntry_encode]

def dimension (x : List Bool) : ℚ := value (dim (ctx x))
def scale (x : List Bool) : ℚ := value (precision (ctx x))
noncomputable def dimension_computes : PolyComputes (fun x=>BinaryRational.encode (dimension x)) :=
  RatOps.nat (ctx_computes.comp dim_computes)
noncomputable def scale_computes : PolyComputes (fun x=>BinaryRational.encode (scale x)) :=
  RatOps.nat (ctx_computes.comp precision_computes)
noncomputable def qvalue (x : List Bool) : ℚ := BinaryRational.decode (entry x)
noncomputable def qvalue_computes : PolyComputes (fun x=>BinaryRational.encode (qvalue x)) := RatOps.ofWords entry_computes
noncomputable def floorValue (x : List Bool) : ℚ := (⌊scale x*qvalue x⌋:ℤ)/scale x
noncomputable def floorValue_computes : PolyComputes (fun x=>BinaryRational.encode (floorValue x)) :=
  RatOps.div (RatOps.floor (RatOps.mul scale_computes qvalue_computes)) scale_computes
def diagonal (x : List Bool) : ℚ := dimension x/scale x
noncomputable def diagonal_computes : PolyComputes (fun x=>BinaryRational.encode (diagonal x)) :=
  RatOps.div dimension_computes scale_computes
noncomputable def entryWords (x : List Bool) : List Bool :=
  if value (row x)≤value (col x) then
    if value (col x)≤value (row x) then BinaryRational.encode (floorValue x+diagonal x)
    else BinaryRational.encode (floorValue x)
  else BinaryRational.encode (floorValue x)
noncomputable def entryWords_computes : PolyComputes entryWords := by
  have hh := (NatOps.le row_computes col_computes).cond
    ((NatOps.le col_computes row_computes).cond (RatOps.add floorValue_computes diagonal_computes)
      floorValue_computes) floorValue_computes
  unfold entryWords
  simpa only [decide_eq_true_eq] using hh
lemma entryWords_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    entryWords (pairBits (pairBits (pack D A,i.val.bits),j.val.bits))=
      BinaryRational.encode (Ellipsoid.gridShape D A i j) := by
  simp only [entryWords,floorValue,qvalue,entry_pack,BinaryRational.decode_encode,diagonal,
    dimension,scale,ctx,row,col,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,
    dim_pack,precision_pack,value_bits,Ellipsoid.gridShape,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Ellipsoid.gridMatrix,Ellipsoid.gridFloor,Fintype.card_fin]
  by_cases h : i=j
  · subst j
    simp only [le_refl,ite_true,Matrix.one_apply_eq,mul_one]
  · have hv : i.val≠j.val := fun hh=>h (Fin.ext hh)
    simp only [Matrix.one_apply_ne h,mul_zero,add_zero]
    split_ifs with hj hi
    · omega
    · rfl
    · rfl

noncomputable def rowInput (x : List Bool) : List Bool := pairBits (x,Indices.run (shape (extractPrefix x)))
noncomputable def rowInput_computes : PolyComputes rowInput :=
  id_computes.pair ((extractPrefix_computes.comp shape_computes).comp Indices.run_computes)
noncomputable def rowWords : List Bool → List Bool := (mapWith entryWords) ∘ rowInput
noncomputable def rowWords_computes : PolyComputes rowWords := rowInput_computes.comp (mapWith_computes entryWords_computes)
lemma rowWords_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    rowWords (pairBits (pack D A,i.val.bits))=rowEncode (Ellipsoid.gridShape D A i) := by
  have hi := indices_ofFn (fun i=>rowEncode (A i))
  change Indices.run (RationalMatrix.encode A)=_ at hi
  simp only [rowWords,Function.comp_apply,rowInput,extractPrefix_pairBits,shape_pack,hi,
    mapWith_ofFn,entryWords_pack,rowEncode_eq]

noncomputable def runInput (x : List Bool) : List Bool := pairBits (x,Indices.run (shape x))
noncomputable def runInput_computes : PolyComputes runInput :=
  id_computes.pair (shape_computes.comp Indices.run_computes)
noncomputable def run : List Bool → List Bool := (mapWith rowWords) ∘ runInput
noncomputable def run_computes : PolyComputes run := runInput_computes.comp (mapWith_computes rowWords_computes)
lemma run_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) :
    run (pack D A)=RationalMatrix.encode (Ellipsoid.gridShape D A) := by
  have hi := indices_ofFn (fun i=>rowEncode (A i))
  change Indices.run (RationalMatrix.encode A)=_ at hi
  simp only [run,Function.comp_apply,runInput,shape_pack,hi,mapWith_ofFn,rowWords_pack]
  rfl
end BinaryEllipsoidGrid
namespace BinaryEllipsoidCut
noncomputable def gridInput (x : List Bool) : List Bool := pairBits (dim x,pairBits (precision x,inflateWords x))
noncomputable def gridInput_computes : PolyComputes gridInput := dim_computes.pair (precision_computes.pair inflateWords_computes)
noncomputable def shapeWords : List Bool → List Bool := BinaryEllipsoidGrid.run ∘ gridInput
noncomputable def shapeWords_computes : PolyComputes shapeWords := gridInput_computes.comp BinaryEllipsoidGrid.run_computes
lemma shapeWords_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    shapeWords (pack H a c D)=RationalMatrix.encode (Ellipsoid.rationalStepShape D H a) := by
  simp only [shapeWords,Function.comp_apply,gridInput,dim_pack,precision_pack,inflateWords_pack]
  exact BinaryEllipsoidGrid.run_pack D (Ellipsoid.rationalInflatedShape H a)
end BinaryEllipsoidCut
end MetricKMedianRecovery.BitMachine

end OAI
