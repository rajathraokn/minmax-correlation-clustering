import PGate
import CorrelationClustering.AstraDeviceWeaveActual

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

def weaveEntry (p : Tape × Tape) := pairBits (flagWords p.1,p.2)

def weaveList (ps : SiblingWords) := WordList.encode (ps.map weaveEntry)

noncomputable def weaveFrame (x : Tape) :=
  let v := discardPrefix x
  let m := flattenWords (extractPrefix v)
  let r := discardPrefix v
  pairBits (pairBits (m,pairBits (r.reverse,[])),[])

noncomputable def weaveFrameProgram : PolyComputes weaveFrame := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := const_computes []
  have m := (b.comp a).comp flattenWordsProgram
  have h := (m.pair (frameProgram (b.comp b) z)).pair z
  simpa only [weaveFrame,Function.comp_def] using h

theorem weave_frame (p : Tape × Tape) :
    weaveFrame (pairBits ([],weaveEntry p)) = protect (weaveBlock p) [] := by
  have f : flattenWords (flagWords p.1) = p.1 := by
    rw [flagWords,flatten_words]
    generalize p.1 = bs
    induction bs <;> simp [*]
  simp only [weaveFrame,weaveEntry,extractPrefix_pairBits,discardPrefix_pairBits,f]
  change UnitBox.wirePair (UnitBox.wirePair p.1 (UnitBox.wirePair p.2.reverse [])) [] = _
  rw [reply_pair,reply_pair,reply_pair,weaveBlock]

noncomputable def weaveStream (x : Tape) :=
  flattenWords (WordList.mapWith weaveFrame (pairBits ([],x)))

noncomputable def weaveStreamProgram : PolyComputes weaveStream := by
  have p := ((const_computes []).pair id_computes).comp (WordList.mapWith_computes weaveFrameProgram)
  simpa only [weaveStream,Function.comp_def,id_eq] using p.comp flattenWordsProgram

theorem weave_stream (ps : SiblingWords) : weaveStream (weaveList ps) = weaveBlocks ps := by
  simp only [weaveStream,weaveList,WordList.mapWith_encode,flatten_words,List.map_map,
    Function.comp_def,weave_frame,weaveBlocks]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.flatten_cons,ih,seriesAux]
    simp only [protect,List.append_nil]

def weaveRequest (a : NodeTask) (L : ℕ) (ps : SiblingWords) :=
  pairBits (sheetDense a,pairBits (a.v,pairBits (trialList L,weaveList ps)))

noncomputable def weaveRestore (x : Tape) :=
  let y := discardPrefix x
  let z := discardPrefix y
  let r := discardPrefix z
  let ms := WordList.mapWith (extractPrefix ∘ discardPrefix) (pairBits ([],r))
  let t := pairBits (pairBits (weaveStream r,[]),[])
  pairBits (extractPrefix x,pairBits (extractPrefix y,pairBits (extractPrefix z,pairBits (ms,t))))

noncomputable def weaveRestoreProgram : PolyComputes weaveRestore := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have e := const_computes []
  have z := b.comp b
  have r := z.comp b
  have ms := (e.pair r).comp (WordList.mapWith_computes (b.comp a))
  have t := ((r.comp weaveStreamProgram).pair e).pair e
  have h := a.pair ((b.comp a).pair ((z.comp a).pair (ms.pair t)))
  simpa only [weaveRestore,Function.comp_def] using h

theorem weave_restore (a : NodeTask) (L : ℕ) (ps : SiblingWords) :
    weaveRestore (weaveRequest a L ps) = sheetRequest a (weaveSheet L ps) := by
  have q : pairBits (pairBits (weaveBlocks ps,[]),[]) =
      protect (protect (weaveBlocks ps) []) [] := by
    change UnitBox.wirePair (UnitBox.wirePair (weaveBlocks ps) []) [] = _
    rw [reply_pair,reply_pair]
  simp only [weaveRestore,weaveRequest,extractPrefix_pairBits,discardPrefix_pairBits,weave_stream,
    q,sheetRequest,weaveSheet]
  simp only [weaveList,WordList.mapWith_encode,List.map_map,Function.comp_def,
    discardPrefix_pairBits,weaveEntry,extractPrefix_pairBits]

theorem weave_limit (ps : SiblingWords) :
    (weaveList ps).length ≤ 2*(WordList.encode ((ps.map Prod.fst).map flagWords)).length +
      (ps.map (fun p => 8*p.1.length + 2*p.2.length + 4)).sum := by
  unfold weaveList
  induction ps with
  | nil => simp [WordList.encode]
  | cons p ps ih =>
    simp only [List.map_cons,WordList.encode,WordList.length_cons,List.sum_cons,
      weaveEntry,pairBits_length] at ih ⊢
    omega

theorem weave_length (a : NodeTask) (L : ℕ) (ps : SiblingWords) (h : hasMatrix a)
    (ok : sheetValid a (weaveFull a L ps)) :
    (weaveRequest a L ps).length ≤ 3000000 * nodeCap a ^ 2 := by
  apply le_trans _ (gate_length a (weaveSheet L ps) h ok)
  have f := weave_limit ps
  have g := weave_size ps
  simp only [weaveRequest,sheetRequest,weaveSheet,pairBits_length]
  omega

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

variable {ι : Type} {f : Tape → Tape}

noncomputable def preparedMachine (p : PolyComputes f) :=
  (afterWord p depthBundle (.inl (.inl .first))).machine

def preparedCost (p : PolyComputes f) (valid : NodeTask → ι → Prop)
    (request : NodeTask → ι → Tape) (a : NodeTask) (m : ℕ) :=
  ∃ i, valid a i ∧
    Nonempty (Turing.TM2OutputsInTime (preparedMachine p) (request a i) (some a.y) m)

theorem prepared_output (p : PolyComputes f) (R : Polynomial ℕ)
    (a : NodeTask) (x : Tape) (eq : f x = nodeWord a) (len : x.length ≤ R.eval (nodeCap a))
    (ok : nodeValid depthBundle (.inl (.inl .first)) a) :
    Nonempty (Turing.TM2OutputsInTime (preparedMachine p) x (some a.y)
      (nodePrice (p.time.comp R) a)) := by
  obtain ⟨le,r,i,hi,run⟩ := ok
  rw [← eq] at run
  rw [nodePrice,Polynomial.eval_comp]
  exact after_word p run hi (len.trans (poly_mono R le))

theorem prepared_rate (p : PolyComputes f) (R : Polynomial ℕ)
    (valid : NodeTask → ι → Prop) (request : NodeTask → ι → Tape)
    (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n)
    (supply : ∀ r, ∀ a ∈ runTasks G r, ∃ i, valid a i ∧
      f (request a i) = nodeWord a ∧ (request a i).length ≤ R.eval (nodeCap a)) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := p.time.comp R
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂ (preparedCost p valid request) (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  intro δ r a P
  obtain ⟨len,eq,bound,steps⟩ := pricing_rate P G ε he q
  refine ⟨len,eq,bound,(runTasks G r).map (nodePrice P),?_,steps⟩
  have ok (b : NodeTask) (hb : b ∈ runTasks G r) :
      preparedCost p valid request b (nodePrice P b) := by
    obtain ⟨i,hi,h,l⟩ := supply r b hb
    exact ⟨i,hi,prepared_output p R b _ h l (((forest_run G r).2 b hb).1)⟩
  clear steps supply
  generalize runTasks G r = xs at *
  induction xs with
  | nil => exact .nil
  | cons b xs ih =>
    exact .cons (ok b List.mem_cons_self) (ih fun c hc => ok c (List.mem_cons_of_mem _ hc))

noncomputable def weaveProgram :
    PolyComputes ((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) :=
  weaveRestoreProgram.comp gateBatchProgram

def weaveValid (a : NodeTask) (i : ℕ × SiblingWords) := sheetValid a (weaveFull a i.1 i.2)

noncomputable def weaveCap : Polynomial ℕ := Polynomial.C 3000000 * Polynomial.X^2

theorem weave_word (a : NodeTask) (L : ℕ) (ps : SiblingWords) (h : hasMatrix a)
    (ok : sheetValid a (weaveFull a L ps)) :
    ((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore)
      (weaveRequest a L ps) = nodeWord a := by
  rw [Function.comp_apply,weave_restore,Function.comp_apply,gate_insert,
    Function.comp_apply,sheet_restore a (gateFill a (weaveSheet L ps)) ok,trim_word a h]

theorem weave_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := weaveProgram.time.comp weaveCap
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂
      (preparedCost weaveProgram weaveValid (fun b i => weaveRequest b i.1 i.2))
      (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  apply prepared_rate weaveProgram weaveCap weaveValid (fun b i => weaveRequest b i.1 i.2) G ε he q
  intro r a ha
  obtain ⟨L,ps,ok⟩ := weave_actual G r a ha
  have h := repack_run G r a ha
  refine ⟨(L,ps),ok,weave_word a L ps h ok,?_⟩
  rw [weaveCap,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  exact weave_length a L ps h ok

#print axioms weaveEntry
#print axioms weaveList
#print axioms weaveFrame
#print axioms weaveFrameProgram
#print axioms weave_frame
#print axioms weaveStream
#print axioms weaveStreamProgram
#print axioms weave_stream
#print axioms weaveRequest
#print axioms weaveRestore
#print axioms weaveRestoreProgram
#print axioms weave_restore
#print axioms weave_limit
#print axioms weave_length
#print axioms preparedMachine
#print axioms preparedCost
#print axioms prepared_output
#print axioms prepared_rate
#print axioms weaveProgram
#print axioms weaveValid
#print axioms weaveCap
#print axioms weave_word
#print axioms weave_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
