import POpal

namespace CorrelationClustering.Astra.UnitBox
open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic

def prismRow {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :=
  pairBits (RationalArray.encode (List.ofFn fun j => (a j : ℚ)),BinaryRational.encode (b : ℚ))

def prismEncoding (q : Question) :=
  pairBits (List.replicate q.cols true,pairBits (List.replicate q.rows true,
    pairBits (Nat.bits 1,WordList.encode (List.ofFn fun i => prismRow (q.coeff i) (q.rhs i)))))

def hitBit (x : List Bool) :=
  (RawDrop.run (pairBits (discardPrefix x,extractPrefix x))).head?.getD false

noncomputable def hitBitProgram : PolyComputes (fun x => [hitBit x]) :=
  ((discardPrefix_computes.pair extractPrefix_computes).comp RawDrop.run_computes).comp
    BitMachine.head_computes


noncomputable def tests (x : List Bool) :=
  (WordList.filterWith hitBit x).head?.getD false

noncomputable def testsProgram : PolyComputes (fun x => [tests x]) :=
  (WordList.filterWith_computes hitBitProgram).comp BitMachine.head_computes

theorem tests_exact (js : List ℕ) (bits : List Bool) :
    tests (pairBits (bits,slotWords js)) = active js bits := by
  rw [tests,slotWords,WordList.filterWith_encode]
  induction js with
  | nil => rfl
  | cons j js ih =>
    have e : hitBit (pairBits (bits,j.bits)) = (bits.drop j).head?.getD false := by
      rw [hitBit,discardPrefix_pairBits,extractPrefix_pairBits,RawDrop.run_encode]
    rw [List.map_cons,List.filter_cons,e]
    change _ = ((bits.drop j).head?.getD false || active js bits)
    cases h : (bits.drop j).head?.getD false with
    | false => exact ih
    | true => rfl

/-- The row template carries positions and the two legal signed fields.
Only the history decides which field is read. -/
def signedField (p : Policy) (i : Fin p.base.rows) (s : ℤ) :=
  prismRow (fun j => s * p.base.coeff i j) (s * p.base.rhs i)

def template (p : Policy) (i : Fin p.base.rows) :=
  WordList.Fold.pack (slotWords (p.slots i)) (signedField p i (-1)) (signedField p i 1)

noncomputable def selectField (x : List Bool) :=
  if tests (pairBits (extractPrefix x,WordList.Fold.items (discardPrefix x))) then
    WordList.Fold.context (discardPrefix x) else WordList.Fold.accum (discardPrefix x)

noncomputable def selectProgram : PolyComputes selectField :=
  ((extractPrefix_computes.pair (discardPrefix_computes.comp WordList.Fold.items_computes)).comp
    testsProgram).cond (discardPrefix_computes.comp WordList.Fold.context_computes)
      (discardPrefix_computes.comp WordList.Fold.accum_computes)

theorem select_exact (p : Policy) (i : Fin p.base.rows) (bits : List Bool) :
    selectField (pairBits (bits,template p i)) = signedField p i (factor (p.slots i) bits) := by
  simp only [selectField,template,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.Fold.items_pack,WordList.Fold.context_pack,WordList.Fold.accum_pack,
    tests_exact,factor]
  split <;> rfl

def policyHeader (p : Policy) :=
  pairBits (List.replicate p.base.cols true,pairBits (List.replicate p.base.rows true,
    pairBits (Nat.bits 1,[])))

def policyContext (p : Policy) :=
  pairBits (policyHeader p,WordList.encode (List.ofFn (template p)))

def proposalBits (x : List Bool) := (true::WordList.Fold.accum x).reverse

noncomputable def proposalProgram : PolyComputes proposalBits :=
  ((const_computes [true]).append WordList.Fold.accum_computes).comp BitMachine.reverse_computes

noncomputable def buildSigned (x : List Bool) :=
  extractPrefix (WordList.Fold.items x) ++
    WordList.mapWith selectField (pairBits (proposalBits x,discardPrefix (WordList.Fold.items x)))

noncomputable def buildProgram : PolyComputes buildSigned := by
  have prefixCode := WordList.Fold.items_computes.comp extractPrefix_computes
  have rowsCode := proposalProgram.pair (WordList.Fold.items_computes.comp discardPrefix_computes)
  have gen := rowsCode.comp (WordList.mapWith_computes selectProgram)
  unfold buildSigned
  simpa only [Function.comp_def] using prefixCode.append gen

theorem build_exact (p : Policy) (w h : List Bool) :
    buildSigned (WordList.Fold.pack (policyContext p) w h) = prismEncoding (propose p h) := by
  simp only [buildSigned,proposalBits,WordList.Fold.items_pack,WordList.Fold.accum_pack,
    policyContext,extractPrefix_pairBits,discardPrefix_pairBits,WordList.mapWith_encode,
    List.map_ofFn,Function.comp_def,select_exact]
  simp only [policyHeader,prismEncoding,List.map_ofFn,Function.comp_def,propose,signedField,
    pairBits,List.append_assoc,List.append_nil]
  rfl

def PrismDecision (f : List Bool → List Bool) :=
  ∀ q : Question, f (prismEncoding q) = [answer q]

theorem prism_build (p : Policy) (w h : List Bool) :
    Nonempty (Turing.TM2OutputsInTime buildProgram.program.machine
      (WordList.Fold.pack (policyContext p) w h) (some (prismEncoding (propose p h)))
      (buildProgram.time.eval (WordList.Fold.pack (policyContext p) w h).length)) := by
  have t := buildProgram.outputs (WordList.Fold.pack (policyContext p) w h)
  rw [build_exact] at t
  exact ⟨t⟩

noncomputable def prismStep (f : List Bool → List Bool) (x : List Bool) :=
  f (buildSigned x) ++ WordList.Fold.accum x

theorem prism_fold {f : List Bool → List Bool} (ok : PrismDecision f)
    (p : Policy) (ws : List (List Bool)) (h : List Bool) :
    ws.foldl (WordList.Fold.operation (prismStep f) (policyContext p)) h =
      decisions p ws.length h := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons,ih,List.length_cons,decisions]
    have e : WordList.Fold.operation (prismStep f) (policyContext p) h w =
        answer (propose p h) :: h := by
      change f (buildSigned (WordList.Fold.pack (policyContext p) w h)) ++
        WordList.Fold.accum (WordList.Fold.pack (policyContext p) w h) = _
      rw [build_exact,WordList.Fold.accum_pack,ok _]
      rfl
    rw [e]

def prismInput (p : Policy) (m : ℕ) :=
  WordList.Fold.pack (WordList.encode (List.replicate m [])) (policyContext p) []

noncomputable def prismScan (f : List Bool → List Bool) :=
  WordList.Fold.run (prismStep f) (2*Polynomial.X)

noncomputable def prismScanProgram {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (prismScan f) :=
  WordList.Fold.run_computes ((buildProgram.comp hf).append WordList.Fold.accum_computes)
    (2*Polynomial.X)

theorem prism_scan {f : List Bool → List Bool} (ok : PrismDecision f) (p : Policy) (m : ℕ) :
    prismScan f (prismInput p m) = opalScan opalDecide p m [] := by
  let ws := List.replicate m ([] : List Bool)
  rw [opal_policy,prismScan,prismInput,WordList.Fold.run_encode _ _ _ _ _ (WordList.encode ws).length]
  · rw [prism_fold ok,List.length_replicate]
  · intro j
    rw [prism_fold ok,decisions_length,List.length_nil,Nat.add_zero]
    exact (List.length_take_le' _ _).trans (WordList.length_le_encode ws)
  · simp only [ws,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      WordList.Fold.length_pack,List.length_nil]
    omega

noncomputable def prismFramed (f : List Bool → List Bool) (x : List Bool) :=
  pairBits (prismScan f (extractPrefix x),discardPrefix x)

noncomputable def prismProgram {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (prismFramed f) :=
  (extractPrefix_computes.comp (prismScanProgram hf)).pair discardPrefix_computes

theorem prism_machine {f : List Bool → List Bool} (hf : PolyComputes f) (ok : PrismDecision f)
    (p : Policy) (m : ℕ) (t : List Bool) :
    Nonempty (Turing.TM2OutputsInTime (prismProgram hf).program.machine
      (pairBits (prismInput p m,t)) (some (pairBits (decisions p m [],t)))
      ((prismProgram hf).time.eval (2*(prismInput p m).length + 1 + t.length))) := by
  have h := (prismProgram hf).outputs (pairBits (prismInput p m,t))
  rw [prismFramed,extractPrefix_pairBits,discardPrefix_pairBits,prism_scan ok,opal_policy,
    pairBits_length] at h
  exact ⟨h⟩

def PrismWeak (f : List Bool → List Bool) :=
  ∀ q : Question, ∃ b : Bool, f (prismEncoding q) = [b] ∧
    (b = true ↔ ∃ x : Fin (q.cols+2) → ℚ,
      ∀ row ∈ opalRows (opalHeight q) q, row.Holds x)

theorem prism_decision {f : List Bool → List Bool} (h : PrismWeak f) : PrismDecision f := by
  intro q
  obtain ⟨b,e,ok⟩ := h q
  rw [e,(Bool.eq_iff_iff).mpr (ok.trans (opal_exact q))]

theorem prism_weak_machine {f : List Bool → List Bool} (hf : PolyComputes f) (weak : PrismWeak f)
    (p : Policy) (m : ℕ) (t : List Bool) :
    Nonempty (Turing.TM2OutputsInTime (prismProgram hf).program.machine
      (pairBits (prismInput p m,t)) (some (pairBits (decisions p m [],t)))
      ((prismProgram hf).time.eval (2*(prismInput p m).length + 1 + t.length))) :=
  prism_machine hf (prism_decision weak) p m t

end CorrelationClustering.Astra.UnitBox

#print axioms CorrelationClustering.Astra.UnitBox.prismRow
#print axioms CorrelationClustering.Astra.UnitBox.prismEncoding
#print axioms CorrelationClustering.Astra.UnitBox.hitBit
#print axioms CorrelationClustering.Astra.UnitBox.hitBitProgram
#print axioms CorrelationClustering.Astra.UnitBox.tests
#print axioms CorrelationClustering.Astra.UnitBox.testsProgram
#print axioms CorrelationClustering.Astra.UnitBox.tests_exact
#print axioms CorrelationClustering.Astra.UnitBox.signedField
#print axioms CorrelationClustering.Astra.UnitBox.template
#print axioms CorrelationClustering.Astra.UnitBox.selectField
#print axioms CorrelationClustering.Astra.UnitBox.selectProgram
#print axioms CorrelationClustering.Astra.UnitBox.select_exact
#print axioms CorrelationClustering.Astra.UnitBox.policyHeader
#print axioms CorrelationClustering.Astra.UnitBox.policyContext
#print axioms CorrelationClustering.Astra.UnitBox.proposalBits
#print axioms CorrelationClustering.Astra.UnitBox.proposalProgram
#print axioms CorrelationClustering.Astra.UnitBox.buildSigned
#print axioms CorrelationClustering.Astra.UnitBox.buildProgram
#print axioms CorrelationClustering.Astra.UnitBox.build_exact
#print axioms CorrelationClustering.Astra.UnitBox.PrismDecision
#print axioms CorrelationClustering.Astra.UnitBox.prism_build
#print axioms CorrelationClustering.Astra.UnitBox.prismStep
#print axioms CorrelationClustering.Astra.UnitBox.prism_fold
#print axioms CorrelationClustering.Astra.UnitBox.prismInput
#print axioms CorrelationClustering.Astra.UnitBox.prismScan
#print axioms CorrelationClustering.Astra.UnitBox.prismScanProgram
#print axioms CorrelationClustering.Astra.UnitBox.prism_scan
#print axioms CorrelationClustering.Astra.UnitBox.prismFramed
#print axioms CorrelationClustering.Astra.UnitBox.prismProgram
#print axioms CorrelationClustering.Astra.UnitBox.prism_machine
#print axioms CorrelationClustering.Astra.UnitBox.PrismWeak
#print axioms CorrelationClustering.Astra.UnitBox.prism_decision
#print axioms CorrelationClustering.Astra.UnitBox.prism_weak_machine
