import PLensFace

namespace CorrelationClustering.Astra.UnitBox
open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid Matrix
open scoped Matrix

def GramSolver (f : List Bool → List Bool) :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ), IsUnit A →
    f (pairBits (RationalMatrix.encode A,RationalMatrix.rowEncode (A *ᵥ x))) =
      RationalMatrix.rowEncode x

theorem gem_unit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (inj : Function.Injective A.mulVec) : IsUnit (Aᵀ*A) := by
  apply mulVec_injective_iff_isUnit.mp
  intro u v huv
  have h : (Aᵀ*A) *ᵥ (u-v) = 0 := by rw [mulVec_sub,huv,sub_self]
  rw [← mulVec_mulVec] at h
  have e := congrArg (dotProduct (u-v)) h
  rw [dotProduct_mulVec,dotProduct_zero,vecMul_transpose,dotProduct_self_eq_zero] at e
  rw [mulVec_sub,sub_eq_zero] at e
  exact inj e

noncomputable def gemPoint (f : List Bool → List Bool) (x : List Bool) :=
  f (pairBits (BinaryExactSolve.gram x,BinaryExactSolve.rhs x))

noncomputable def gemPointProgram {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (gemPoint f) :=
  (BinaryExactSolve.gram_computes.pair BinaryExactSolve.rhs_computes).comp hf

theorem gem_point {f : List Bool → List Bool} (ok : GramSolver f)
    {n : ℕ} (rs : List (Row n)) (B : ℕ)
    (hf : ∃ x : Fin n → ℝ, (∀ q ∈ rs, q.RealHolds x) ∧ ∀ j, |x j| ≤ (B:ℝ)) :
    ∃ x : Fin n → ℚ, gemPoint f (BinaryRationalDecision.pack rs B) = RationalMatrix.rowEncode x ∧
      ∀ q ∈ rs, q.Holds x := by
  let ps := finalFace rs B
  let C := rowMatrix ps
  have hu := gem_unit C (finalFace_rat_injective rs B hf)
  obtain ⟨z,hz⟩ := finalFace_feasible rs B hf
  obtain ⟨x,hx⟩ := (rational_witness n (faceRows (withBox rs B) ps)).mp
    ⟨z,(faceRows_holds _ _ _).mpr ⟨hz.1,hz.2.1⟩⟩
  have e := (faceRows_holds (withBox rs B) ps (fun j => (x j:ℝ))).mp
    (fun q hq => (Row.realHolds_cast _ _).mpr (hx q hq))
  have sol : C *ᵥ x = rowBounds ps := by
    funext i
    have eq := e.2 ps[i] (List.getElem_mem _)
    unfold Row.realValue at eq
    change (∑ j, ps[i].coeff j * x j) = ps[i].bound
    have inj : Function.Injective (fun r : ℚ => (r:ℝ)) := Rat.cast_injective
    apply inj
    simpa only [Rat.cast_sum,Rat.cast_mul] using eq
  refine ⟨x,?_,fun q hq => hx q (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hq)))⟩
  rw [gemPoint,BinaryExactSolve.gram_pack,BinaryExactSolve.rhs_pack]
  have h := ok (Cᵀ*C) x hu
  rw [← mulVec_mulVec,sol] at h
  exact h

def gemRows (q : Question) := List.ofFn fun i => integerRow (q.coeff i) (q.rhs i)

theorem gem_encoding (q : Question) :
    prismEncoding q = BinaryRationalDecision.pack (gemRows q) 1 := by
  simp only [lumen_encoding,BinaryBoundedDecision.pack,BinaryRationalDecision.pack,
    gemRows,List.length_ofFn]

theorem gem_question {f : List Bool → List Bool} (ok : GramSolver f) (q : Question)
    (yes : Feasible q) :
    ∃ x : Fin q.cols → ℚ, gemPoint f (prismEncoding q) = RationalMatrix.rowEncode x ∧
      ∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ) := by
  rw [gem_encoding]
  obtain ⟨x,hx,hb⟩ := yes
  have valid : ∀ a ∈ gemRows q, a.RealHolds x := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    simpa [integerRow,Row.RealHolds,Row.realValue] using hx i
  obtain ⟨y,hy,le⟩ := gem_point ok (gemRows q) 1 ⟨x,valid,by simpa using hb⟩
  exact ⟨y,hy,fun i => le _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

theorem gem_wire_row (qs : List ℚ) : RationalArray.encode qs = wireRow qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change true::wirePair (wireRat q) (RationalArray.encode qs) = _
    rw [ih,wireRow]

noncomputable def gemItem (f : List Bool → List Bool) (x : List Bool) :=
  if decide (x = []) then [] else
    pairBits (extractPrefix x.tail,true :: gemPoint f (lumenFace (prepare (discardPrefix x.tail))))

noncomputable def gemItemProgram {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (gemItem f) := by
  have t := WordOperations.tail_computes
  have y := (((t.comp discardPrefix_computes).comp prepareProgram).comp lumenFaceProgram).comp
    (gemPointProgram hf)
  exact isEmpty_computes.cond (const_computes []) ((t.comp extractPrefix_computes).pair
    (y.comp (WordOperations.prefix_computes true)))

noncomputable def gemRun (f : List Bool → List Bool) (x : List Bool) :=
  let y := lumenRoute x
  pairBits (gemItem f (extractPrefix y),discardPrefix y)

noncomputable def gemProgram {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (gemRun f) :=
  lumenRouteProgram.comp ((extractPrefix_computes.comp (gemItemProgram hf)).pair discardPrefix_computes)

theorem gem_wire {f : List Bool → List Bool} (ok : GramSolver f) (ks : List KeyInput)
    (t : List Bool) : WireResult ks t (gemRun f (wireInput (ks,t))) := by
  simp only [gemRun,lumen_route,lumenResult,extractPrefix_pairBits,discardPrefix_pairBits,WireResult]
  cases h : selectJob (numberJobs ks) with
  | none => rfl
  | some a =>
    obtain ⟨x,hx,rows⟩ := gem_question ok _ ((lumen_prefix _ _).mp h).1
    refine ⟨x,?_,rows⟩
    simp only [Option.map_some,WordList.Find.optionEncode,gemItem,List.cons_ne_nil,
      decide_false,ite_false,List.tail_cons,budgetWord,extractPrefix_pairBits,
      discardPrefix_pairBits,lumen_face,hx,RationalMatrix.rowEncode,gem_wire_row]
    rfl

end CorrelationClustering.Astra.UnitBox

#print axioms CorrelationClustering.Astra.UnitBox.GramSolver
#print axioms CorrelationClustering.Astra.UnitBox.gem_unit
#print axioms CorrelationClustering.Astra.UnitBox.gemPoint
#print axioms CorrelationClustering.Astra.UnitBox.gemPointProgram
#print axioms CorrelationClustering.Astra.UnitBox.gem_point
#print axioms CorrelationClustering.Astra.UnitBox.gemRows
#print axioms CorrelationClustering.Astra.UnitBox.gem_encoding
#print axioms CorrelationClustering.Astra.UnitBox.gem_question
#print axioms CorrelationClustering.Astra.UnitBox.gem_wire_row
#print axioms CorrelationClustering.Astra.UnitBox.gemItem
#print axioms CorrelationClustering.Astra.UnitBox.gemItemProgram
#print axioms CorrelationClustering.Astra.UnitBox.gemRun
#print axioms CorrelationClustering.Astra.UnitBox.gemProgram
#print axioms CorrelationClustering.Astra.UnitBox.gem_wire
