import PWord
import CorrelationClustering.AstraDevicePricingRate
import CorrelationClustering.AstraBoxScore

namespace CorrelationClustering.Astra.UnitBox

open OAI.MetricKMedianRecovery
open BitMachine
open BinaryArithmetic

def scoreRead (x : List Bool) : ScoreRow :=
  (value (extractPrefix x),value (extractPrefix (discardPrefix x)),
    value (discardPrefix (discardPrefix x)))

theorem score_pair (s : ScoreRow) :
    scorePack s = pairBits (s.1.bits,pairBits (s.2.1.bits,s.2.2.bits)) := rfl

theorem score_read (s : ScoreRow) : scoreRead (scorePack s) = s := by
  simp only [score_pair,scoreRead,extractPrefix_pairBits,discardPrefix_pairBits,value_bits]

def scoreOp (x : List Bool) :=
  scorePack (scoreStep (scoreRead (WordList.Fold.accum x)) (scoreRead (WordList.Fold.context x)))

noncomputable def scoreOpProgram : PolyComputes scoreOp := by
  have s := WordList.Fold.accum_computes
  have q := WordList.Fold.context_computes
  have l := extractPrefix_computes
  have r := discardPrefix_computes
  have a := s.comp l
  have b := (s.comp r).comp l
  have d := (s.comp r).comp r
  have i := q.comp l
  have j := (q.comp r).comp l
  have k := (q.comp r).comp r
  have x := NatOps.mul (NatOps.add (NatOps.mul i d) a) k
  have y := NatOps.add (NatOps.mul j d) (NatOps.mul b k)
  have z := NatOps.mul d k
  have program := x.pair (y.pair z)
  unfold scoreOp
  simpa only [Function.comp_def,value_bits,score_pair,scoreStep,scoreRead] using program

theorem score_eval (qs : List ScoreRow) (s : ScoreRow) :
    (qs.map scorePack).foldl (WordList.Fold.operation scoreOp []) (scorePack s) =
      scorePack (qs.foldl scoreStep s) := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    have step : WordList.Fold.operation scoreOp [] (scorePack s) (scorePack q) =
        scorePack (scoreStep s q) := by
      change scoreOp (WordList.Fold.pack [] (scorePack q) (scorePack s)) = _
      rw [scoreOp,WordList.Fold.accum_pack,WordList.Fold.context_pack,score_read,score_read]
    rw [List.map_cons,List.foldl_cons,step,List.foldl_cons,ih]

def scoreInput (qs : List ScoreRow) :=
  WordList.Fold.pack (WordList.encode (qs.map scorePack)) [] (scorePack scoreSeed)

noncomputable def scoreRun := WordList.Fold.run scoreOp (8*Polynomial.X)

noncomputable def scoreProgram : PolyComputes scoreRun :=
  WordList.Fold.run_computes scoreOpProgram (8*Polynomial.X)

theorem score_run (qs : List ScoreRow) : scoreRun (scoreInput qs) = scorePack (scoreFold qs) := by
  let ws := qs.map scorePack
  rw [scoreRun,scoreInput,WordList.Fold.run_encode _ _ _ _ _
    (5*(ws.map List.length).sum+7)]
  · exact score_eval qs scoreSeed
  · intro j
    rw [← List.map_take,score_eval]
    simpa only [ws,List.map_map,Function.comp_def,scoreFold] using score_prefix qs j
  · simp only [ws,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      WordList.Fold.length_pack,WordList.length_encode,List.length_nil]
    have h : (scorePack scoreSeed).length = 3 := by simp [score_size,scoreSeed,← Nat.size_eq_bits_len]
    omega

noncomputable def scoreMachine :
    Turing.TapePoly scoreInput id (fun qs => scorePack (scoreFold qs)) :=
  scoreProgram.reencode _ _ score_run

theorem score_steps (qs : List ScoreRow) :
    (scoreMachine.outputsFun qs).steps ≤ scoreMachine.time.eval
      (4*((qs.map (fun q => (scorePack q).length)).sum+qs.length)+5) := by
  have e : (scoreInput qs).length =
      4*((qs.map (fun q => (scorePack q).length)).sum+qs.length)+5 := by
    simp only [scoreInput,WordList.Fold.length_pack,WordList.length_encode,List.map_map,
      Function.comp_def,List.length_map,List.length_nil]
    rw [show (scorePack scoreSeed).length = 3 by simp [score_size,scoreSeed,← Nat.size_eq_bits_len]]
    omega
  rw [← e]
  exact (scoreMachine.outputsFun qs).steps_le_m

#print axioms scoreRead
#print axioms score_pair
#print axioms score_read
#print axioms scoreOp
#print axioms scoreOpProgram
#print axioms score_eval
#print axioms scoreInput
#print axioms scoreRun
#print axioms scoreProgram
#print axioms score_run
#print axioms scoreMachine
#print axioms score_steps

def scoresInput (rows : List (List ScoreRow)) :=
  pairBits ([],WordList.encode (rows.map scoreInput))

def scoresOutput (rows : List (List ScoreRow)) :=
  WordList.encode (rows.map fun xs => scorePack (scoreFold xs))

noncomputable def scoresRun := WordList.mapWith (scoreRun ∘ discardPrefix)

noncomputable def scoresProgram : PolyComputes scoresRun :=
  WordList.mapWith_computes (discardPrefix_computes.comp scoreProgram)

theorem scores_run (rows : List (List ScoreRow)) :
    scoresRun (scoresInput rows) = scoresOutput rows := by
  simp only [scoresRun,scoresInput,scoresOutput,WordList.mapWith_encode,List.map_map,
    Function.comp_def,discardPrefix_pairBits,score_run]

noncomputable def scoresMachine :
    Turing.TapePoly scoresInput id scoresOutput :=
  scoresProgram.reencode _ _ scores_run

def scoreBudget (qs : List ScoreRow) :=
  4*((qs.map (fun q => (scorePack q).length)).sum+qs.length)+5

theorem scores_steps (rows : List (List ScoreRow)) :
    (scoresMachine.outputsFun rows).steps ≤ scoresMachine.time.eval
      (1+2*(rows.map scoreBudget).sum+2*rows.length) := by
  have one (qs : List ScoreRow) : (scoreInput qs).length = scoreBudget qs := by
    simp only [scoreBudget,scoreInput,WordList.Fold.length_pack,WordList.length_encode,
      List.map_map,Function.comp_def,List.length_map,List.length_nil]
    rw [show (scorePack scoreSeed).length = 3 by simp [score_size,scoreSeed,← Nat.size_eq_bits_len]]
    omega
  have len : (scoresInput rows).length = 1+2*(rows.map scoreBudget).sum+2*rows.length := by
    simp only [scoresInput,pairBits_length,WordList.length_encode,List.map_map,Function.comp_def,
      List.length_map,List.length_nil,one]
    rw [show (fun x => scoreBudget x) = scoreBudget from rfl]
    omega
  rw [← len]
  exact (scoresMachine.outputsFun rows).steps_le_m

#print axioms scoresInput
#print axioms scoresOutput
#print axioms scoresRun
#print axioms scoresProgram
#print axioms scores_run
#print axioms scoresMachine
#print axioms scoreBudget
#print axioms scores_steps
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery.BitMachine

theorem packed_scores (ss : List UnitBox.ScoreRow) :
    WordList.encode (ss.map UnitBox.scorePack) = packedScores ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons,WordList.encode,ih]
    rfl

theorem packed_output (rows : List (List UnitBox.ScoreRow)) :
    UnitBox.scoresOutput rows = packedScores (rows.map UnitBox.scoreFold) := by
  rw [← packed_scores,List.map_map]
  rfl

#print axioms packedScores
#print axioms packed_scores
#print axioms packed_output
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox

def maskBit (b : Bool) : List Bool := if b then [] else [true]

def maskWord (xs : List Bool) := pairBits ([],WordList.encode (xs.map maskBit))

noncomputable def hitCount :=
  WordList.lengthBits ∘ WordList.filterWith (fun w => decide (discardPrefix w = []))

noncomputable def hitProgram : PolyComputes hitCount :=
  (WordList.filterWith_computes (discardPrefix_computes.comp isEmpty_computes)).comp
    WordList.lengthBits_computes

theorem hit_count (xs : List Bool) : hitCount (maskWord xs) = (maskHits xs).bits := by
  simp only [hitCount,Function.comp_apply,maskWord,WordList.filterWith_encode,
    discardPrefix_pairBits,WordList.lengthBits_encode,maskHits]
  have e : ((xs.map maskBit).filter (fun w => decide (w = []))) = (xs.filter id).map maskBit := by
    induction xs with
    | nil => rfl
    | cons b xs ih => cases b <;> simp [maskBit] at ih ⊢ <;> exact ih
  rw [e,List.length_map]

def cleanFrac (a : ℕ) (x : List Bool) :=
  if decide (value (discardPrefix x) = 0) then scorePack (a,0,1) else pairBits (a.bits,x)

noncomputable def cleanProgram (a : ℕ) : PolyComputes (cleanFrac a) :=
  (discardPrefix_computes.comp BinaryDivision.zeroTest_computes).cond
    (const_computes (scorePack (a,0,1))) ((const_computes a.bits).pair id_computes)

theorem clean_frac (a b d : ℕ) :
    cleanFrac a (pairBits (b.bits,d.bits)) = scorePack (maskFrac a b d) := by
  simp only [cleanFrac,discardPrefix_pairBits,value_bits,decide_eq_true_eq,maskFrac]
  split <;> rfl

def maskPairWord (p : MaskPair) := pairBits (maskWord p.1,maskWord p.2)

noncomputable def termWord (x : List Bool) :=
  cleanFrac 1 (pairBits (hitCount (extractPrefix (discardPrefix x)),
    hitCount (discardPrefix (discardPrefix x))))

noncomputable def termProgram : PolyComputes termWord := by
  have p := (((discardPrefix_computes.comp extractPrefix_computes).comp hitProgram).pair
    ((discardPrefix_computes.comp discardPrefix_computes).comp hitProgram)).comp (cleanProgram 1)
  unfold termWord
  simpa only [Function.comp_def] using p

theorem term_word (t : List Bool) (p : MaskPair) :
    termWord (pairBits (t,maskPairWord p)) = scorePack (maskFrac 1 (maskHits p.1) (maskHits p.2)) := by
  simp only [termWord,maskPairWord,discardPrefix_pairBits,extractPrefix_pairBits,hit_count,clean_frac]

def maskRow (xs : List MaskPair) := WordList.encode (xs.map maskPairWord)

noncomputable def maskPrepare (x : List Bool) :=
  WordList.Fold.pack (WordList.reverse (WordList.mapWith termWord x ++
    WordList.mapWith (cleanFrac 0 ∘ extractPrefix) x)) [] (scorePack scoreSeed)

noncomputable def prepareProgram : PolyComputes maskPrepare := by
  have p := WordList.Fold.pack_computes (((WordList.mapWith_computes termProgram).append
    (WordList.mapWith_computes (extractPrefix_computes.comp (cleanProgram 0)))).comp
      WordList.reverse_computes) (const_computes []) (const_computes (scorePack scoreSeed))
  unfold maskPrepare
  simpa only [Function.comp_def] using p

theorem prepare_job (k m : ℕ) (xs : List MaskPair) :
    maskPrepare (pairBits (pairBits (k.bits,m.bits),maskRow xs)) = scoreInput (maskJob k m xs) := by
  simp only [maskPrepare,maskRow,WordList.mapWith_encode,
    extractPrefix_pairBits,clean_frac,List.map_map,Function.comp_def,term_word,
    ← WordList.encode_append,WordList.reverse_encode,scoreInput,maskJob,
    List.map_reverse,List.map_append]

def maskInput (s : ℕ × ℕ × List (List MaskPair)) :=
  pairBits (pairBits (s.1.bits,s.2.1.bits),WordList.encode (s.2.2.map maskRow))

noncomputable def maskProgram :=
  WordList.mapWith_computes (prepareProgram.comp scoreProgram)

theorem mask_run (s : ℕ × ℕ × List (List MaskPair)) :
    WordList.mapWith (scoreRun ∘ maskPrepare) (maskInput s) = maskOutput s := by
  simp only [maskInput,WordList.mapWith_encode,List.map_map,Function.comp_def,
    prepare_job,score_run,maskOutput,← packed_scores]

noncomputable def maskMachine :
    Turing.TapePoly maskInput id maskOutput :=
  maskProgram.reencode _ _ mask_run

theorem mask_word_size (xs : List Bool) (n : ℕ) (len : xs.length ≤ n) :
    (maskWord xs).length ≤ 1+n*4 := by
  have h := WordList.encode_le_bound (xs.map maskBit) 1 (by
    intro w hw
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hw
    cases b <;> decide)
  rw [List.length_map] at h
  simp only [maskWord,pairBits_length,List.length_nil]
  omega

theorem mask_row_size (xs : List MaskPair) (n : ℕ) (len : xs.length ≤ n)
    (ok : ∀ p ∈ xs, p.1.length ≤ n ∧ p.2.length ≤ n) :
    (maskRow xs).length ≤ n*(2*(4+12*n)+2) := by
  have h := WordList.encode_le_bound (xs.map maskPairWord) (4+12*n) (by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    have a := mask_word_size p.1 n (ok p hp).1
    have b := mask_word_size p.2 n (ok p hp).2
    simp only [maskPairWord,pairBits_length]
    omega)
  rw [List.length_map] at h
  exact h.trans (Nat.mul_le_mul_right _ len)

theorem mask_size (k m n : ℕ) (rs : List (List MaskPair)) (len : rs.length = m)
    (ok : ∀ r ∈ rs, r.length ≤ n ∧ ∀ p ∈ r, p.1.length ≤ n ∧ p.2.length ≤ n) :
    (maskInput (k,m,rs)).length ≤
      2*(2*k.size+1+m.size)+1+m*(2*(n*(2*(4+12*n)+2))+2) := by
  have h := WordList.encode_le_bound (rs.map maskRow) (n*(2*(4+12*n)+2)) (by
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    exact mask_row_size r n (ok r hr).1 (ok r hr).2)
  rw [List.length_map,len] at h
  simp only [maskInput,pairBits_length,Nat.size_eq_bits_len]
  exact Nat.add_le_add_left h _

theorem mask_steps (k m n : ℕ) (rs : List (List MaskPair)) (len : rs.length = m)
    (ok : ∀ r ∈ rs, r.length ≤ n ∧ ∀ p ∈ r, p.1.length ≤ n ∧ p.2.length ≤ n) :
    (maskMachine.outputsFun (k,m,rs)).steps ≤ maskMachine.time.eval
      (2*(2*k.size+1+m.size)+1+m*(2*(n*(2*(4+12*n)+2))+2)) := by
  have mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)
  apply (maskMachine.outputsFun (k,m,rs)).steps_le_m.trans
  apply mono
  exact mask_size k m n rs len ok

#print axioms mask_word_size
#print axioms mask_row_size
#print axioms mask_size
#print axioms mask_steps

#print axioms maskHits
#print axioms maskFrac
#print axioms maskJob
#print axioms maskBit
#print axioms maskWord
#print axioms hitCount
#print axioms hitProgram
#print axioms hit_count
#print axioms cleanFrac
#print axioms cleanProgram
#print axioms clean_frac
#print axioms maskPairWord
#print axioms termWord
#print axioms termProgram
#print axioms term_word
#print axioms maskRow
#print axioms maskPrepare
#print axioms prepareProgram
#print axioms prepare_job
#print axioms maskInput
#print axioms maskOutput
#print axioms maskProgram
#print axioms mask_run
#print axioms maskMachine
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic

def probeWord (x : List Bool) :=
  maskBit (decide (BinaryRational.decode (discardPrefix x) ≤ BinaryRational.decode (extractPrefix x)))

noncomputable def probeProgram : PolyComputes probeWord := by
  have cmp := RatOps.le (RatOps.ofWords discardPrefix_computes) (RatOps.ofWords extractPrefix_computes)
  have p := cmp.cond (const_computes []) (const_computes [true])
  unfold probeWord maskBit
  exact p

def probeArray (x : List Bool) :=
  pairBits ([],WordList.mapWith probeWord x)

noncomputable def probeArrayProgram : PolyComputes probeArray :=
  (const_computes []).pair (WordList.mapWith_computes probeProgram)

theorem probe_array (q : ℚ) (xs : List ℚ) :
    probeArray (pairBits (BinaryRational.encode q,RationalArray.encode xs)) =
      maskWord (xs.map (fun x => decide (x ≤ q))) := by
  simp only [probeArray,RationalArray.encode,WordList.mapWith_encode,probeWord,
    discardPrefix_pairBits,extractPrefix_pairBits,BinaryRational.decode_encode,
    maskWord,List.map_map,Function.comp_def]

def probePair (x : List Bool) :=
  pairBits (probeArray (pairBits (extractPrefix (extractPrefix x),discardPrefix x)),
    probeArray (pairBits (discardPrefix (extractPrefix x),discardPrefix x)))

noncomputable def probePairProgram : PolyComputes probePair := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have p := (((a.comp a).pair b).comp probeArrayProgram).pair
    (((a.comp b).pair b).comp probeArrayProgram)
  unfold probePair
  simpa only [Function.comp_def] using p

def cutWord (m u i : ℕ) :=
  let a := 2*((m : ℚ)+i)
  pairBits (BinaryRational.encode (a/u),BinaryRational.encode ((a+2)/u))

theorem probe_pair (m u i : ℕ) (xs : List ℚ) :
    probePair (pairBits (cutWord m u i,RationalArray.encode xs)) =
      maskPairWord (distanceCuts m u i xs) := by
  simp only [probePair,cutWord,extractPrefix_pairBits,discardPrefix_pairBits,probe_array,
    maskPairWord,distanceCuts]

def calcCuts (x : List Bool) :=
  cutWord (value (extractPrefix (extractPrefix x))) (value (discardPrefix (extractPrefix x)))
    (value (discardPrefix x))

noncomputable def calcProgram : PolyComputes calcCuts := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have h := RatOps.mul (RatOps.const 2) (RatOps.add (RatOps.nat (a.comp a)) (RatOps.nat b))
  have u := RatOps.nat (a.comp b)
  have p := (RatOps.div h u).pair (RatOps.div (RatOps.add h (RatOps.const 2)) u)
  unfold calcCuts cutWord
  simpa only [Function.comp_def] using p

def distanceTable (rows : List (List ℚ)) := WordList.encode (rows.map RationalArray.encode)

def cutContext (m u : ℕ) (rows : List (List ℚ)) :=
  pairBits (pairBits (m.bits,u.bits),distanceTable rows)

def probeTick (x : List Bool) :=
  WordList.mapWith probePair (pairBits
    (calcCuts (pairBits (extractPrefix (extractPrefix x),discardPrefix x)),discardPrefix (extractPrefix x)))

noncomputable def tickProgram : PolyComputes probeTick := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have p := ((((a.comp a).pair b).comp calcProgram).pair (a.comp b)).comp
    (WordList.mapWith_computes probePairProgram)
  unfold probeTick
  simpa only [Function.comp_def] using p

theorem probe_tick (m u i : ℕ) (rows : List (List ℚ)) :
    probeTick (pairBits (cutContext m u rows,i.bits)) =
      maskRow (rows.map (distanceCuts m u i)) := by
  simp only [probeTick,cutContext,calcCuts,extractPrefix_pairBits,discardPrefix_pairBits,
    value_bits,distanceTable,WordList.mapWith_encode,List.map_map,Function.comp_def,probe_pair,maskRow]

def trialList (m : ℕ) := WordList.encode (List.replicate m [])

noncomputable def probeAll (x : List Bool) :=
  let trials := extractPrefix (extractPrefix x)
  let u := discardPrefix (extractPrefix x)
  let rows := discardPrefix x
  let c := pairBits (pairBits (WordList.lengthBits trials,u),rows)
  WordList.mapWith probeTick (pairBits (c,WordList.Indices.run trials))

noncomputable def allProgram : PolyComputes probeAll := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have t := a.comp a
  have c := ((t.comp WordList.lengthBits_computes).pair (a.comp b)).pair b
  have p := (c.pair (t.comp WordList.Indices.run_computes)).comp
    (WordList.mapWith_computes tickProgram)
  unfold probeAll
  simpa only [Function.comp_def] using p

theorem probe_all (m u : ℕ) (rows : List (List ℚ)) :
    probeAll (pairBits (pairBits (trialList m,u.bits),distanceTable rows)) =
      WordList.encode ((distanceMasks m u rows).map maskRow) := by
  simp only [probeAll,trialList,extractPrefix_pairBits,discardPrefix_pairBits,WordList.lengthBits_encode,
    WordList.Indices.run_encode,List.length_replicate,WordList.mapWith_encode,List.map_map,
    Function.comp_def,distanceMasks]
  exact congrArg WordList.encode (List.map_congr_left (fun i _ => probe_tick m u i rows))

def addrWords (js : List ℕ) := WordList.encode (js.map Nat.bits)

def squareWords (js : List (List ℕ)) := WordList.encode (js.map addrWords)

def cellDefault (xs : List Bool) := if decide (xs = []) then BinaryRational.encode 0 else xs

noncomputable def defaultProgram : PolyComputes cellDefault :=
  isEmpty_computes.cond (const_computes (BinaryRational.encode 0)) id_computes

noncomputable def distCell (x : List Bool) :=
  cellDefault (WordList.Lookup.run (pairBits (discardPrefix x,extractPrefix x)))

noncomputable def distCellProgram : PolyComputes distCell :=
  ((discardPrefix_computes.pair extractPrefix_computes).comp WordList.Lookup.run_computes).comp
    defaultProgram

theorem dist_cell (xs : List ℚ) (j : ℕ) :
    distCell (pairBits (RationalArray.encode xs,j.bits)) =
      BinaryRational.encode (xs[j]?.getD 0) := by
  rw [distCell,discardPrefix_pairBits,extractPrefix_pairBits,RationalArray.encode,
    WordList.Lookup.run_encode,List.getElem?_map]
  cases xs[j]? with
  | none => rfl
  | some q =>
    have ne : BinaryRational.encode q ≠ [] := by
      intro h
      have e := BinaryRational.encode_length q
      rw [h,List.length_nil] at e
      omega
    change cellDefault (BinaryRational.encode q) = BinaryRational.encode q
    simp [cellDefault,ne]

theorem dist_cells (xs : List ℚ) (js : List ℕ) :
    WordList.mapWith distCell (pairBits (RationalArray.encode xs,addrWords js)) =
      RationalArray.encode (js.map fun j => xs[j]?.getD 0) := by
  simp only [addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,dist_cell]
  simp only [RationalArray.encode,List.map_map,Function.comp_def]

def distReply (B : ℕ) (xs : List ℚ) (t : List Bool) :=
  pairBits (pairBits (B.bits,true::RationalArray.encode xs),t)

theorem dist_reply {d : ℕ} (B : ℕ) (v : Fin d → ℚ) (t : List Bool) :
    distReply B (List.ofFn v) t = UnitBox.wirePair (UnitBox.pointWord B v) t := by
  have e (qs : List ℚ) : RationalArray.encode qs = UnitBox.wireRow qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      change true::UnitBox.wirePair (UnitBox.wireRat q) (RationalArray.encode qs) = _
      rw [ih,UnitBox.wireRow]
  rw [distReply,e]
  rfl

noncomputable def distSquare (x : List Bool) :=
  let vals := (discardPrefix (extractPrefix (discardPrefix x))).tail
  WordList.mapWith (WordList.mapWith distCell) (pairBits (vals,extractPrefix x))

noncomputable def squareProgram : PolyComputes distSquare := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have vs := ((b.comp a).comp b).comp WordOperations.tail_computes
  have p := (vs.pair a).comp (WordList.mapWith_computes (WordList.mapWith_computes distCellProgram))
  unfold distSquare
  simpa only [Function.comp_def] using p

theorem dist_square (js : List (List ℕ)) (B : ℕ) (xs : List ℚ) (t : List Bool) :
    distSquare (pairBits (squareWords js,distReply B xs t)) =
      distanceTable (js.map fun row => row.map fun j => xs[j]?.getD 0) := by
  simp only [distSquare,squareWords,distReply,extractPrefix_pairBits,discardPrefix_pairBits,
    List.tail_cons,WordList.mapWith_encode,List.map_map,Function.comp_def,dist_cells,distanceTable]

def distanceInput (k m u : ℕ) (js : List (List ℕ)) (w : List Bool) :=
  pairBits (k.bits,pairBits (pairBits (trialList m,u.bits),pairBits (squareWords js,w)))

noncomputable def prepareDistance (x : List Bool) :=
  let q := extractPrefix (discardPrefix x)
  let m := WordList.lengthBits (extractPrefix q)
  let table := distSquare (discardPrefix (discardPrefix x))
  pairBits (pairBits (extractPrefix x,m),probeAll (pairBits (q,table)))

noncomputable def distanceProgram : PolyComputes prepareDistance := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have q := b.comp a
  have m := (q.comp a).comp WordList.lengthBits_computes
  have table := (b.comp b).comp squareProgram
  have p := (a.pair m).pair ((q.pair table).comp allProgram)
  unfold prepareDistance
  simpa only [Function.comp_def] using p

theorem prepare_distance (k m u : ℕ) (js : List (List ℕ)) (B : ℕ) (xs : List ℚ) (t : List Bool) :
    prepareDistance (distanceInput k m u js (distReply B xs t)) =
      maskInput (k,m,distanceMasks m u (js.map fun row => row.map fun j => xs[j]?.getD 0)) := by
  have len : WordList.lengthBits (trialList m) = m.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  simp only [prepareDistance,distanceInput,extractPrefix_pairBits,discardPrefix_pairBits,len,
    dist_square,probe_all,maskInput]

noncomputable def distanceRun := WordList.mapWith (UnitBox.scoreRun ∘ maskPrepare) ∘ prepareDistance

noncomputable def fullDistanceProgram : PolyComputes distanceRun :=
  distanceProgram.comp maskProgram

theorem distance_run (k m u : ℕ) (js : List (List ℕ)) (B : ℕ) (xs : List ℚ) (t : List Bool) :
    distanceRun (distanceInput k m u js (distReply B xs t)) = distanceOutput k m u js xs := by
  rw [distanceRun,Function.comp_apply,prepare_distance,mask_run]
  rfl

noncomputable def onTapes {f : List Bool → List Bool} (p : PolyComputes f) :
    Turing.TapePoly id id f :=
  p.reencode id id (fun _ => rfl)

noncomputable def distanceMachine : Turing.TapePoly id id distanceRun :=
  onTapes fullDistanceProgram

theorem distance_success {d : ℕ} (k m u : ℕ) (js : List (List ℕ)) (B : ℕ)
    (v : Fin d → ℚ) (t : List Bool) :
    distanceRun (distanceInput k m u js (UnitBox.wirePair (UnitBox.pointWord B v) t)) =
      distanceOutput k m u js (List.ofFn v) := by
  rw [← dist_reply,distance_run]

theorem trial_size (m : ℕ) : (trialList m).length = 2*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold trialList at *
    rw [List.replicate_succ,WordList.encode,WordList.length_cons,ih,List.length_nil]
    omega

theorem addr_size (js : List ℕ) (n d : ℕ) (len : js.length ≤ n)
    (ok : ∀ a ∈ js, a < d) : (addrWords js).length ≤ n*(2*d+2) := by
  have h := WordList.encode_le_bound (js.map Nat.bits) d (by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    rw [Nat.size_eq_bits_len]
    have b : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
    exact b.trans (ok j hj).le)
  rw [List.length_map] at h
  exact h.trans (Nat.mul_le_mul_right _ len)

theorem square_size (js : List (List ℕ)) (n d : ℕ) (len : js.length ≤ n)
    (ok : ∀ row ∈ js, row.length ≤ n ∧ ∀ a ∈ row, a < d) :
    (squareWords js).length ≤ n*(2*(n*(2*d+2))+2) := by
  have h := WordList.encode_le_bound (js.map addrWords) (n*(2*d+2)) (by
    intro w hw
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hw
    exact addr_size row n d (ok row hr).1 (ok row hr).2)
  rw [List.length_map] at h
  exact h.trans (Nat.mul_le_mul_right _ len)

def distanceCap (k m u n d L : ℕ) :=
  2*k.size+1+(2*(2*(2*m)+1+u.size)+1+(2*(n*(2*(n*(2*d+2))+2))+1+L))

theorem distance_size (k m u n d L : ℕ) (js : List (List ℕ)) (w : List Bool)
    (len : js.length ≤ n) (ok : ∀ row ∈ js, row.length ≤ n ∧ ∀ a ∈ row, a < d)
    (hw : w.length ≤ L) :
    (distanceInput k m u js w).length ≤ distanceCap k m u n d L := by
  have h := square_size js n d len ok
  simp only [distanceInput,distanceCap,pairBits_length,Nat.size_eq_bits_len,trial_size]
  omega

theorem poly_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)

theorem distance_steps (k m u n d L : ℕ) (js : List (List ℕ)) (w : List Bool)
    (len : js.length ≤ n) (ok : ∀ row ∈ js, row.length ≤ n ∧ ∀ a ∈ row, a < d)
    (hw : w.length ≤ L) :
    (distanceMachine.outputsFun (distanceInput k m u js w)).steps ≤
      distanceMachine.time.eval (distanceCap k m u n d L) := by
  apply (distanceMachine.outputsFun _).steps_le_m.trans
  apply poly_mono
  exact distance_size k m u n d L js w len ok hw

def squareCell (x : List Bool) :=
  (squareIndex (value (extractPrefix (extractPrefix x))) (value (discardPrefix x))
    (value (discardPrefix (extractPrefix x)))).bits

noncomputable def indexProgram : PolyComputes squareCell := by
  have a := extractPrefix_computes
  have y := discardPrefix_computes
  have n := a.comp a
  have x := a.comp y
  have b := NatOps.mul n n
  have p := NatOps.add (NatOps.mul y (NatOps.mul n b))
    (NatOps.add (NatOps.mul x b) (NatOps.add (NatOps.mul y n) x))
  unfold squareCell squareIndex
  simpa only [Function.comp_def,value_bits] using p

def indexRow (x : List Bool) :=
  WordList.mapWith squareCell (pairBits (pairBits (extractPrefix (extractPrefix x),discardPrefix x),
    discardPrefix (extractPrefix x)))

noncomputable def rowProgram : PolyComputes indexRow := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have p := (((a.comp a).pair b).pair (a.comp b)).comp (WordList.mapWith_computes indexProgram)
  unfold indexRow
  simpa only [Function.comp_def] using p

def vertexInput (n : ℕ) (pts : List ℕ) := pairBits (n.bits,addrWords pts)

theorem index_row (n i : ℕ) (pts : List ℕ) :
    indexRow (pairBits (vertexInput n pts,i.bits)) =
      addrWords (pts.map fun y => squareIndex n y i) := by
  simp only [indexRow,vertexInput,addrWords,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.mapWith_encode,List.map_map,Function.comp_def,squareCell,value_bits]

def indexAll (x : List Bool) := WordList.mapWith indexRow (pairBits (x,discardPrefix x))

noncomputable def indicesProgram : PolyComputes indexAll := by
  have p := (id_computes.pair discardPrefix_computes).comp (WordList.mapWith_computes rowProgram)
  unfold indexAll
  simpa only [Function.comp_def,id_eq] using p

theorem index_all (n : ℕ) (pts : List ℕ) :
    indexAll (vertexInput n pts) = squareWords (squareKeys n pts) := by
  have e : discardPrefix (vertexInput n pts) = addrWords pts := discardPrefix_pairBits _ _
  rw [indexAll,e,addrWords,WordList.mapWith_encode]
  simp only [List.map_map,Function.comp_def,index_row,squareWords,squareKeys]

def vertexRequest (k m u n : ℕ) (pts : List ℕ) (w : List Bool) :=
  pairBits (k.bits,pairBits (pairBits (trialList m,u.bits),pairBits (vertexInput n pts,w)))

def expandRequest (x : List Bool) :=
  let q := discardPrefix x
  let r := discardPrefix q
  pairBits (extractPrefix x,pairBits (extractPrefix q,pairBits
    (indexAll (extractPrefix r),discardPrefix r)))

noncomputable def expandProgram : PolyComputes expandRequest := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have r := b.comp b
  have p := a.pair ((b.comp a).pair (((r.comp a).comp indicesProgram).pair (r.comp b)))
  unfold expandRequest
  simpa only [Function.comp_def] using p

theorem expand_request (k m u n : ℕ) (pts : List ℕ) (w : List Bool) :
    expandRequest (vertexRequest k m u n pts w) = distanceInput k m u (squareKeys n pts) w := by
  simp only [expandRequest,vertexRequest,distanceInput,extractPrefix_pairBits,discardPrefix_pairBits,index_all]

noncomputable def vertexRun := distanceRun ∘ expandRequest

noncomputable def vertexProgram : PolyComputes vertexRun :=
  expandProgram.comp fullDistanceProgram

noncomputable def vertexMachine : Turing.TapePoly id id vertexRun := onTapes vertexProgram

theorem vertex_success {d : ℕ} (k m u n : ℕ) (pts : List ℕ) (B : ℕ)
    (v : Fin d → ℚ) (t : List Bool) :
    vertexRun (vertexRequest k m u n pts (UnitBox.wirePair (UnitBox.pointWord B v) t)) =
      distanceOutput k m u (squareKeys n pts) (List.ofFn v) := by
  rw [vertexRun,Function.comp_apply,expand_request,distance_success]

def vertexCap (k m u n L : ℕ) :=
  2*k.size+1+(2*(2*(2*m)+1+u.size)+1+(2*(2*n.size+1+n*(2*n+2))+1+L))

theorem vertex_size (k m u n L : ℕ) (pts : List ℕ) (w : List Bool)
    (len : pts.length ≤ n) (ok : ∀ a ∈ pts, a < n) (hw : w.length ≤ L) :
    (vertexRequest k m u n pts w).length ≤ vertexCap k m u n L := by
  have h := addr_size pts n n len ok
  simp only [vertexRequest,vertexInput,vertexCap,pairBits_length,Nat.size_eq_bits_len,trial_size]
  omega

theorem vertex_steps (k m u n L : ℕ) (pts : List ℕ) (w : List Bool)
    (len : pts.length ≤ n) (ok : ∀ a ∈ pts, a < n) (hw : w.length ≤ L) :
    (vertexMachine.outputsFun (vertexRequest k m u n pts w)).steps ≤
      vertexMachine.time.eval (vertexCap k m u n L) := by
  apply (vertexMachine.outputsFun _).steps_le_m.trans
  apply poly_mono
  exact vertex_size k m u n L pts w len ok hw

#print axioms distanceCuts
#print axioms distanceMasks
#print axioms distanceOutput
#print axioms probeWord
#print axioms probeProgram
#print axioms probeArray
#print axioms probeArrayProgram
#print axioms probe_array
#print axioms probePair
#print axioms probePairProgram
#print axioms cutWord
#print axioms probe_pair
#print axioms calcCuts
#print axioms calcProgram
#print axioms distanceTable
#print axioms cutContext
#print axioms probeTick
#print axioms tickProgram
#print axioms probe_tick
#print axioms trialList
#print axioms probeAll
#print axioms allProgram
#print axioms probe_all
#print axioms addrWords
#print axioms squareWords
#print axioms cellDefault
#print axioms defaultProgram
#print axioms distCell
#print axioms distCellProgram
#print axioms dist_cell
#print axioms dist_cells
#print axioms distReply
#print axioms dist_reply
#print axioms distSquare
#print axioms squareProgram
#print axioms dist_square
#print axioms distanceInput
#print axioms prepareDistance
#print axioms distanceProgram
#print axioms prepare_distance
#print axioms distanceRun
#print axioms fullDistanceProgram
#print axioms distance_run
#print axioms onTapes
#print axioms distanceMachine
#print axioms distance_success
#print axioms trial_size
#print axioms addr_size
#print axioms square_size
#print axioms distanceCap
#print axioms distance_size
#print axioms poly_mono
#print axioms distance_steps
#print axioms squareIndex
#print axioms squareKeys
#print axioms squareCell
#print axioms indexProgram
#print axioms indexRow
#print axioms rowProgram
#print axioms vertexInput
#print axioms index_row
#print axioms indexAll
#print axioms indicesProgram
#print axioms index_all
#print axioms vertexRequest
#print axioms expandRequest
#print axioms expandProgram
#print axioms expand_request
#print axioms vertexRun
#print axioms vertexProgram
#print axioms vertexMachine
#print axioms vertex_success
#print axioms vertexCap
#print axioms vertex_size
#print axioms vertex_steps
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
