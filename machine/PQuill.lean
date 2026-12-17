import PFlare
import CorrelationClustering.AstraDeviceQuillRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History
open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 250000

def quillWord (q : Quill) := pairBits (q.1.bits,pairBits (q.2.1.bits,q.2.2.bits))

def quillList (n i : ℕ) := WordList.encode ((quillRows n i).map quillWord)

def quillWidths (n i : ℕ) := pairBits ((fernWidth n i).bits,(fernWidth n (i-1)).bits)

def quillAdd (t : Tape) :=
  let v := extractPrefix t
  let k := value (extractPrefix v)
  let w := discardPrefix v
  let q := discardPrefix t
  let y := discardPrefix q
  quillWord (k * value (extractPrefix w) + value (extractPrefix q) + 1,
    k * value (discardPrefix w) + value (extractPrefix y) + 1,value (discardPrefix y) + 1)

noncomputable def quillAddProgram : PolyComputes quillAdd := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have k := a.comp a
  have w := a.comp b
  have y := b.comp b
  have one := const_computes (1:ℕ).bits
  have l := NatOps.add (NatOps.add (NatOps.mul k (w.comp a)) (b.comp a)) one
  have r := NatOps.add (NatOps.add (NatOps.mul k (w.comp b)) (y.comp a)) one
  have h := l.pair (r.pair (NatOps.add (y.comp b) one))
  simpa only [quillAdd,quillWord,value_bits,Function.comp_def] using h

noncomputable def quillBlock (t : Tape) :=
  let v := extractPrefix t
  let e := discardPrefix t
  let k := vineId (value (extractPrefix e),value (discardPrefix e))
  WordList.mapWith quillAdd (pairBits (pairBits (k.bits,extractPrefix v),discardPrefix v))

noncomputable def quillBlockProgram : PolyComputes quillBlock := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have k := vineIdProgram (b.comp a) (b.comp b)
  have h := ((k.pair (a.comp a)).pair (a.comp b)).comp (WordList.mapWith_computes quillAddProgram)
  simpa only [quillBlock,Function.comp_def] using h

theorem quill_block (n i : ℕ) (e : ℕ × ℕ) :
    quillBlock (pairBits (pairBits (quillWidths n i,quillList n i),siftEdge e)) =
      WordList.encode (((quillRows n i).map (quillRise n i e)).map quillWord) := by
  simp only [quillBlock,quillWidths,quillList,siftEdge,extractPrefix_pairBits,
    discardPrefix_pairBits,value_bits,WordList.mapWith_encode,List.map_map,Function.comp_def,
    quillAdd,quillWord,quillRise,Prod.mk.eta]

noncomputable def quillBuild (t : Tape) :=
  let ids := WordList.Indices.run (extractPrefix t)
  WordList.cons (quillWord (0,0,0))
    (WordList.flatMapWith quillBlock (pairBits (discardPrefix t,siftProduct ids)))

noncomputable def quillBuildProgram : PolyComputes quillBuild := by
  have ids := extractPrefix_computes.comp WordList.Indices.run_computes
  have p := (discardPrefix_computes.pair (ids.comp siftProductProgram)).comp
    (WordList.flatMapWith_computes quillBlockProgram)
  exact WordList.cons_computes (const_computes (quillWord (0,0,0))) p

theorem quill_build (n i : ℕ) :
    quillBuild (pairBits (trialList n,pairBits (quillWidths n i,quillList n i))) =
      quillList n (i+1) := by
  have e : WordList.Indices.run (trialList n) = addrWords (List.range n) := by
    rw [trialList,WordList.Indices.run_encode,List.length_replicate,addrWords]
  rw [quillBuild,extractPrefix_pairBits,discardPrefix_pairBits,e,sift_product]
  have target : quillList n (i+1) = WordList.cons (quillWord (0,0,0))
      (WordList.encode ((quillEdges n).flatMap fun p =>
        ((quillRows n i).map (quillRise n i p)).map quillWord)) := by
    rw [quillList,quill_step,List.map_cons,List.map_flatMap,WordList.encode]
  rw [target]
  simp only [WordList.flatMapWith,Function.comp_def,siftEdges,WordList.mapWith_encode,
    WordList.Flatten.run_encode,List.map_map,quill_block,WordList.Flatten.encode_flatMap,
    quillEdges]

def quillStage (n i : ℕ) (t : Tape) :=
  pairBits (flareStage n i t,quillList n i)

noncomputable def quillInit (book : Tape) := pairBits (flareInit book,quillList 0 0)

noncomputable def quillInitProgram : PolyComputes quillInit :=
  flareInitProgram.pair (const_computes (quillList 0 0))

theorem quill_init (as : List FrontRow) :
    quillInit (facetBook as) = quillStage as.length 0 (flareTail as) := by
  rw [quillInit,flare_init]
  rfl

noncomputable def quillExpand (t : Tape) :=
  let v := extractPrefix t
  let d := discardPrefix v
  let w := pairBits (WordList.lengthBits (extractPrefix d),
    WordList.lengthBits (extractPrefix (discardPrefix d)))
  pairBits (flareExpand v,quillBuild (pairBits (extractPrefix v,pairBits (w,discardPrefix t))))

noncomputable def quillExpandProgram : PolyComputes quillExpand := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have d := a.comp b
  have len := WordList.lengthBits_computes
  have w := ((d.comp a).comp len).pair (((d.comp b).comp a).comp len)
  exact (a.comp flareExpandProgram).pair (((a.comp a).pair (w.pair b)).comp quillBuildProgram)

theorem quill_expand (n i : ℕ) (t : Tape) :
    quillExpand (quillStage n i t) = quillStage n (i+1) t := by
  have len (k : ℕ) : WordList.lengthBits (trialList k) = k.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  rw [quillExpand,quillStage,extractPrefix_pairBits,discardPrefix_pairBits,flare_expand,quillStage]
  congr 2
  simpa only [flareStage,extractPrefix_pairBits,discardPrefix_pairBits,len,quillWidths] using
    quill_build n i

theorem quill_list_cap (n r i : ℕ) (hi : i ≤ r) :
    (quillList n i).length ≤ clockCap n r := by
  obtain ⟨len,small⟩ := quill_bound n i
  have h := WordList.encode_le_bound ((quillRows n i).map quillWord) (6*quillLimit n i+2) (by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    obtain ⟨a,b,c⟩ := small q hq
    have x := (WordList.Indices.bits_length_le _).trans a
    have y := (WordList.Indices.bits_length_le _).trans b
    have z := (WordList.Indices.bits_length_le _).trans c
    simp only [quillWord,pairBits_length]
    omega)
  rw [List.length_map] at h
  exact h.trans ((Nat.mul_le_mul_right _ len).trans (quill_cap n r i hi))

theorem quill_stage_cap {n : ℕ} (pos neg : Fin n → Finset (Fin n)) (r i : ℕ) (hi : i ≤ r) :
    (quillStage n i (flareTail (frontGraph pos neg))).length ≤ 6*clockCap n r := by
  have room := flare_room pos neg r
  have cap := flare_cap n r i hi
  have len := quill_list_cap n r i hi
  simp only [quillStage,pairBits_length,flare_size]
  omega

noncomputable def quillMachine : ℕ → BitMachine.Program
  | 0 => quillInitProgram.program
  | i+1 => Composition.program (quillMachine i) quillExpandProgram.program

noncomputable def quillTime := quillInitProgram.time + quillExpandProgram.time

theorem quill_lift {f : Tape → Tape} (p : PolyComputes f) (x y : Tape)
    (out : f x = y) (m : ℕ) (len : x.length ≤ m)
    (le : p.time.eval m ≤ quillTime.eval m) :
    Nonempty (Turing.TM2OutputsInTime p.program.machine x (some y) (quillTime.eval m)) := by
  subst y
  have h := p.outputs x
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans ((polynomial_monotone p.time len).trans le)⟩⟩

theorem quill_chain {n : ℕ} (pos neg : Fin n → Finset (Fin n)) (r i : ℕ) (hi : i ≤ r) :
    let as := frontGraph pos neg
    Nonempty (Turing.TM2OutputsInTime (quillMachine i).machine (facetBook as)
      (some (quillStage n i (flareTail as))) ((i+1)*quillTime.eval (6*clockCap n r))) := by
  intro as
  have room : 4*r+1+(flareTail as).length ≤ clockCap n r := flare_room pos neg r
  induction i with
  | zero =>
    rw [quillMachine,Nat.zero_add,one_mul]
    have eq : quillInit (facetBook as) = quillStage n 0 (flareTail as) := by
      rw [quill_init]
      rw [show as.length = n from (front_size pos neg).1]
    apply quill_lift quillInitProgram _ _ eq
    · rw [flareTail,pairBits_length] at room
      dsimp only at room
      omega
    · rw [quillTime,Polynomial.eval_add]
      exact Nat.le_add_right _ _
  | succ i ih =>
    obtain ⟨prior⟩ := ih (by omega)
    have len := quill_stage_cap pos neg r i (by omega)
    obtain ⟨step⟩ := quill_lift quillExpandProgram _ _ (quill_expand n i (flareTail as)) _ len (by
      rw [quillTime,Polynomial.eval_add]
      exact Nat.le_add_left _ _)
    rw [quillMachine,Nat.succ_mul (i+1),Nat.add_comm ((i+1)*quillTime.eval (6*clockCap n r))]
    exact ⟨Composition.outputs (quillMachine i) quillExpandProgram.program prior step⟩

def quillOutput {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :=
  quillStage n r (pairBits (flareInput G,relaySuffix n))

theorem quill_machine {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    Nonempty (Turing.TM2OutputsInTime (quillMachine r).machine (flareInput G)
      (some (quillOutput G r)) ((quillPrice quillTime).eval (clockCap n r))) := by
  obtain ⟨h⟩ := quill_chain G.pos G.neg r r le_rfl
  rw [flareTail,(front_size G.pos G.neg).1] at h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans (quill_charge quillTime n r)⟩⟩

theorem quill_front {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) (lp : BitMachine.Program)
    (S : Polynomial ℕ) (h : RelayFront lp S G r (quillOutput G r)) :
    RelayFront (Composition.program (quillMachine r) lp) (S + quillPrice quillTime)
      G r (flareInput G) := by
  obtain ⟨out,ok,⟨last⟩⟩ := h
  obtain ⟨first⟩ := quill_machine G r
  refine ⟨out,ok,?_⟩
  rw [Polynomial.eval_add]
  exact ⟨Composition.outputs (quillMachine r) lp first last⟩

noncomputable def quillJob (t : Tape) :=
  let v := extractPrefix t
  let q := discardPrefix t
  let s := extractPrefix (extractPrefix v)
  let d := discardPrefix (discardPrefix s)
  let u := discardPrefix d
  let book := extractPrefix (discardPrefix u)
  let top := pairBits (WordList.lengthBits (extractPrefix u),discardPrefix (discardPrefix q))
  let left := pairBits (extractPrefix s,extractPrefix q)
  let mid := pairBits (book,discardPrefix v)
  let last := pairBits (WordList.lengthBits (extractPrefix d),extractPrefix (discardPrefix q))
  pairBits (top,pairBits (left,pairBits (mid,last)))

noncomputable def quillJobProgram : PolyComputes quillJob := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have s := (a.comp a).comp a
  have d := (s.comp b).comp b
  have u := d.comp b
  have book := (u.comp b).comp a
  have top := ((u.comp a).comp WordList.lengthBits_computes).pair ((b.comp b).comp b)
  have left := (s.comp a).pair (b.comp a)
  have mid := book.pair (a.comp b)
  have last := ((d.comp a).comp WordList.lengthBits_computes).pair ((b.comp b).comp a)
  have h := top.pair (left.pair (mid.pair last))
  simpa only [quillJob,Function.comp_def] using h

noncomputable def quillBatch (t : Tape) :=
  let x := extractPrefix t
  let s := extractPrefix x
  pairBits (pairBits (extractPrefix s,extractPrefix (discardPrefix s)),
    WordList.mapWith quillJob (pairBits (t,discardPrefix x)))

noncomputable def quillBatchProgram : PolyComputes quillBatch := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have s := a.comp a
  have h := (s.comp a).pair ((s.comp b).comp a)
  have jobs := (id_computes.pair (a.comp b)).comp (WordList.mapWith_computes quillJobProgram)
  simpa only [quillBatch,Function.comp_def,id_eq] using h.pair jobs

theorem quill_batch {n : ℕ} (G : SignedGraph (Fin n)) (r B : ℕ) :
    quillBatch (pairBits (quillOutput G r,B.bits)) = facetBatch (frontGraph G.pos G.neg) n r B := by
  have len (k : ℕ) : WordList.lengthBits (trialList k) = k.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  simp only [quillBatch,quillOutput,quillStage,flareStage,quillList,quillRows,
    extractPrefix_pairBits,discardPrefix_pairBits,WordList.mapWith_encode,List.map_map,
    Function.comp_def,quillJob,quillWord,quillRow,flareInput,len,facetBatch,facetJobs,
    facetInput,facetCtx]

noncomputable def quillTrial := facetPack ∘ quillBatch

noncomputable def quillTrialProgram : PolyComputes quillTrial :=
  quillBatchProgram.comp facetPackProgram

theorem quill_trials {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    WordList.mapWith quillTrial (pairBits (quillOutput G r,addrWords (List.range (n+1)))) =
      WordList.encode ((relayTrials G r).map (facetTail n)) := by
  rw [addrWords,WordList.mapWith_encode,relayTrials,sparseTrials,List.map_map,List.map_map]
  apply congrArg WordList.encode
  apply List.map_congr_left
  intro b hb
  have le : b ≤ (List.finRange n).length := by
    rw [List.length_finRange]
    exact Nat.le_of_lt_succ (List.mem_range.mp hb)
  simp only [Function.comp_def,quillTrial,quill_batch,min_eq_left le]
  exact facet_tail G.pos G.neg r b le

noncomputable def quillRun (t : Tape) :=
  let v := extractPrefix t
  let ys := discardPrefix (discardPrefix (discardPrefix (discardPrefix v)))
  let bs := WordList.Indices.run (WordList.cons [] (extractPrefix v))
  pairBits (pairBits (extractPrefix ys,WordList.mapWith quillTrial (pairBits (t,bs))),
    discardPrefix ys)

noncomputable def quillRunProgram : PolyComputes quillRun := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have ys := (((a.comp b).comp b).comp b).comp b
  have bs := (WordList.cons_computes (const_computes []) (a.comp a)).comp WordList.Indices.run_computes
  have ts := (id_computes.pair bs).comp (WordList.mapWith_computes quillTrialProgram)
  have h := ((ys.comp a).pair ts).pair (ys.comp b)
  simpa only [quillRun,Function.comp_def,id_eq] using h

def quillLPInput {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :=
  pairBits (pairBits (flareInput G,WordList.encode ((relayTrials G r).map (facetTail n))),relaySuffix n)

theorem quill_run {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    quillRun (quillOutput G r) = quillLPInput G r := by
  have ids : WordList.Indices.run (WordList.cons [] (trialList n)) = addrWords (List.range (n+1)) := by
    have e : WordList.cons [] (trialList n) = trialList (n+1) := by
      rw [trialList,trialList,List.replicate_succ,WordList.encode]
    rw [e,trialList,WordList.Indices.run_encode,List.length_replicate,addrWords]
  rw [quillLPInput,← quill_trials]
  simp only [quillRun,quillOutput,quillStage,flareStage,extractPrefix_pairBits,
    discardPrefix_pairBits,ids]

noncomputable def quillSetup (r : ℕ) :=
  Composition.program (quillMachine r) quillRunProgram.program

noncomputable def quillCost :=
  quillRunProgram.time.comp (6 * Polynomial.X) + quillPrice quillTime

theorem quill_setup {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    Nonempty (Turing.TM2OutputsInTime (quillSetup r).machine (flareInput G)
      (some (quillLPInput G r)) (quillCost.eval (clockCap n r))) := by
  obtain ⟨prior⟩ := quill_machine G r
  have len : (quillOutput G r).length ≤ 6*clockCap n r := by
    have h := quill_stage_cap G.pos G.neg r r le_rfl
    rw [flareTail,(front_size G.pos G.neg).1] at h
    exact h
  have step := quillRunProgram.outputs (quillOutput G r)
  rw [quill_run] at step
  have last : Turing.TM2OutputsInTime quillRunProgram.program.machine (quillOutput G r)
      (some (quillLPInput G r)) (quillRunProgram.time.eval (6*clockCap n r)) :=
    ⟨step.toEvalsTo,step.steps_le_m.trans (polynomial_monotone quillRunProgram.time len)⟩
  rw [quillCost,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_X]
  exact ⟨Composition.outputs (quillMachine r) quillRunProgram.program prior last⟩

theorem quill_setup_front {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) (lp : BitMachine.Program)
    (S : Polynomial ℕ) (h : RelayFront lp S G r (quillLPInput G r)) :
    RelayFront (Composition.program (quillSetup r) lp) (S + quillCost) G r (flareInput G) := by
  obtain ⟨out,ok,⟨last⟩⟩ := h
  obtain ⟨first⟩ := quill_setup G r
  refine ⟨out,ok,?_⟩
  rw [Polynomial.eval_add]
  exact ⟨Composition.outputs (quillSetup r) lp first last⟩

noncomputable def quillTapeBound := quillRunProgram.lengthPolynomial.comp (6 * Polynomial.X)

theorem quill_lp_size {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    (quillLPInput G r).length ≤ quillTapeBound.eval (clockCap n r) := by
  have h := quill_stage_cap G.pos G.neg r r le_rfl
  rw [flareTail,(front_size G.pos G.neg).1] at h
  rw [quillTapeBound,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,← quill_run]
  exact (quillRunProgram.length_bound _).trans (polynomial_monotone _ h)

def QuillSolver (f : Tape → Tape) :=
  ∀ {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ), 2 ≤ n → 0 < r →
    RootResult ((relayTrials G r).map SparseTrial.key) (relaySuffix n) (f (quillLPInput G r))

theorem quill_solve {f : Tape → Tape} (p : PolyComputes f) (ok : QuillSolver f)
    {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (hr : 0 < r) :
    RelayFront (Composition.program (quillSetup r) p.program)
      (p.time.comp quillTapeBound + quillCost) G r (flareInput G) := by
  apply quill_setup_front
  refine ⟨_,ok G r hn hr,?_⟩
  have h := p.outputs (quillLPInput G r)
  rw [Polynomial.eval_comp]
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans (polynomial_monotone _ (quill_lp_size G r))⟩⟩

theorem quill_pipeline {f : Tape → Tape} (p : PolyComputes f) (ok : QuillSolver f)
    {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let S := p.time.comp quillTapeBound + quillCost
    let T := (S + relayTime) + (handoffPrefixTime + clockTime)
    let lp := Composition.program (quillSetup r) p.program
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ∃ t ≤ ((clockStages r+3)*T.eval 678) * n^(800360*⌈1/δ⌉₊*(14*T.natDegree)),
      Nonempty (Turing.TM2OutputsInTime (Composition.program lp (relayMachine r)).machine
        (flareInput G) (some (twigIds (barkVec (vectorLabels a.1)))) t)) :=
  relay_pipeline (fun r => Composition.program (quillSetup r) p.program)
    (p.time.comp quillTapeBound + quillCost) (fun H => flareInput H)
    (fun H r hn hr => quill_solve p ok H r hn hr) G ε he q

#print axioms quillWord
#print axioms quillList
#print axioms quillWidths
#print axioms quillAdd
#print axioms quillAddProgram
#print axioms quillBlock
#print axioms quillBlockProgram
#print axioms quill_block
#print axioms quillBuild
#print axioms quillBuildProgram
#print axioms quill_build
#print axioms quillStage
#print axioms quillInit
#print axioms quillInitProgram
#print axioms quill_init
#print axioms quillExpand
#print axioms quillExpandProgram
#print axioms quill_expand
#print axioms quill_list_cap
#print axioms quill_stage_cap
#print axioms quillMachine
#print axioms quillTime
#print axioms quill_lift
#print axioms quill_chain
#print axioms quillOutput
#print axioms quill_machine
#print axioms quill_front
#print axioms quillJob
#print axioms quillJobProgram
#print axioms quillBatch
#print axioms quillBatchProgram
#print axioms quill_batch
#print axioms quillTrial
#print axioms quillTrialProgram
#print axioms quill_trials
#print axioms quillRun
#print axioms quillRunProgram
#print axioms quillLPInput
#print axioms quill_run
#print axioms quillSetup
#print axioms quillCost
#print axioms quill_setup
#print axioms quill_setup_front
#print axioms quillTapeBound
#print axioms quill_lp_size
#print axioms QuillSolver
#print axioms quill_solve
#print axioms quill_pipeline
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
