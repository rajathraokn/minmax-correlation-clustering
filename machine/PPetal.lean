import PVine
import CorrelationClustering.AstraDevicePetalRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst


theorem petal_budget (qs : List ℚ) : petalBudget qs ≤ (RationalArray.encode qs).length := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    simp only [petalBudget,List.map_cons,List.sum_cons,RationalArray.encode,WordList.encode,
      WordList.cons,List.length_cons,pairBits_length,BinaryRational.encode_length,digits] at ih ⊢
    omega

def petalOp (x : Tape) := BinaryRational.addWords (discardPrefix x)

noncomputable def petalOpProgram : PolyComputes petalOp :=
  discardPrefix_computes.comp BinaryRational.addWords_computes

theorem petal_acc (qs : List ℚ) (a : ℚ) :
    (qs.map BinaryRational.encode).foldl (WordList.Fold.operation petalOp [])
      (BinaryRational.encode a) = BinaryRational.encode (qs.sum + a) := by
  induction qs generalizing a with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons,List.foldl_cons,List.sum_cons]
    have e : WordList.Fold.operation petalOp [] (BinaryRational.encode a)
        (BinaryRational.encode q) = BinaryRational.encode (q+a) := by
      rw [WordList.Fold.operation,petalOp,discardPrefix_pairBits,BinaryRational.addWords_pair]
    rw [e,ih,add_left_comm,add_assoc]

noncomputable def petalTotal (x : Tape) :=
  WordList.Fold.run petalOp (5*Polynomial.X+6)
    (WordList.Fold.pack x [] (BinaryRational.encode 0))

noncomputable def petalTotalProgram : PolyComputes petalTotal := by
  have p := WordList.Fold.pack_computes id_computes (const_computes []) (RatOps.const 0)
  have f := p.comp (WordList.Fold.run_computes petalOpProgram (5*Polynomial.X+6))
  simpa only [petalTotal,Function.comp_def,id_eq] using f

theorem petal_total (qs : List ℚ) :
    petalTotal (RationalArray.encode qs) = BinaryRational.encode qs.sum := by
  let ws := qs.map BinaryRational.encode
  rw [petalTotal,RationalArray.encode,WordList.Fold.run_encode petalOp (5*Polynomial.X+6)
    [] (BinaryRational.encode 0) ws (3*(WordList.encode ws).length+6)]
  · unfold ws
    rw [petal_acc,add_zero]
  · intro j
    have h := (petal_budget (qs.take j)).trans (by
      rw [RationalArray.encode,List.map_take]
      exact WordList.length_encode_take ws j :
      (RationalArray.encode (qs.take j)).length ≤ (WordList.encode ws).length)
    have b := petal_partial qs j
    unfold ws at h ⊢
    rw [← List.map_take,petal_acc,add_zero,BinaryRational.encode_length]
    unfold petalSize at b
    omega
  · rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
      Polynomial.eval_ofNat,WordList.Fold.length_pack]
    omega

def petalChoose (x : Tape) :=
  if rationalLE x then discardPrefix x else extractPrefix x

noncomputable def petalChooseProgram : PolyComputes petalChoose :=
  rationalLEProgram.cond discardPrefix_computes extractPrefix_computes

noncomputable def petalWeight (x : Tape) :=
  let p := discardPrefix x
  let w := siftValue x
  let v := siftValue (pairBits (extractPrefix x,pairBits (discardPrefix p,extractPrefix p)))
  petalChoose (pairBits (v,w))

noncomputable def petalWeightProgram : PolyComputes petalWeight := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have v := (a.pair ((b.comp b).pair (b.comp a))).comp siftValueProgram
  have p := (v.pair siftValueProgram).comp petalChooseProgram
  unfold petalWeight
  simpa only [Function.comp_def] using p

theorem petal_weight (m : ℕ) (xs : List ℚ) (p : ℕ × ℕ) :
    petalWeight (pairBits (siftContext m (stretchRows xs),siftEdge p)) =
      BinaryRational.encode (sprigWeight m xs p) := by
  have e : pairBits (discardPrefix (siftEdge p),extractPrefix (siftEdge p)) =
      siftEdge p.swap := by rw [siftEdge,discardPrefix_pairBits,extractPrefix_pairBits]; rfl
  simp only [petalWeight,extractPrefix_pairBits,discardPrefix_pairBits,e,sift_value,petalChoose,rationalLE,
    BinaryRational.decode_encode,decide_eq_true_eq,sprigWeight,min_def]
  split <;> rfl

def petalEntryWord (z : PetalEntry) := pairBits (siftEdge z.1,RationalArray.encode z.2)

noncomputable def petalQuot (x : Tape) :=
  let v := extractPrefix x
  let z := discardPrefix x
  let q := distCell (pairBits (discardPrefix z,discardPrefix v))
  let w := petalWeight (pairBits (extractPrefix v,extractPrefix z))
  BinaryRational.divWords (pairBits (q,w))

noncomputable def petalQuotProgram : PolyComputes petalQuot := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have q := ((b.comp b).pair (a.comp b)).comp distCellProgram
  have w := ((a.comp a).pair (b.comp a)).comp petalWeightProgram
  have h := (q.pair w).comp BinaryRational.divWords_computes
  unfold petalQuot
  simpa only [Function.comp_def] using h

theorem petal_quot (m : ℕ) (xs : List ℚ) (i : ℕ) (z : PetalEntry) :
    petalQuot (pairBits (pairBits (siftContext m (stretchRows xs),i.bits),petalEntryWord z)) =
      BinaryRational.encode (petalTerm m xs i z) := by
  simp only [petalQuot,petalEntryWord,extractPrefix_pairBits,discardPrefix_pairBits,
    dist_cell,petal_weight,BinaryRational.divWords_pair,petalTerm,petalAt]

def petalContext (m K : ℕ) (xs : List ℚ) (zs : List PetalEntry) :=
  pairBits (siftContext m xs,pairBits (K.bits,WordList.encode (zs.map petalEntryWord)))

noncomputable def petalSingle (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let d := extractPrefix v
  let t := discardPrefix v
  let xs := discardPrefix d
  let ctx := pairBits (pairBits (extractPrefix d,stretchRun xs),i)
  let terms := WordList.mapWith petalQuot (pairBits (ctx,discardPrefix t))
  let a := distCell (pairBits (xs,i))
  let sum := BinaryRational.addWords (pairBits (a,petalTotal terms))
  BinaryRational.divWords (pairBits (sum,BinaryRational.natWords (extractPrefix t)))

noncomputable def petalSingleProgram : PolyComputes petalSingle := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have d := a.comp a
  have t := a.comp b
  have xs := d.comp b
  have ctx := ((d.comp a).pair (xs.comp stretchProgram)).pair b
  have terms := (ctx.pair (t.comp b)).comp (WordList.mapWith_computes petalQuotProgram)
  have q := (xs.pair b).comp distCellProgram
  have s := (q.pair (terms.comp petalTotalProgram)).comp BinaryRational.addWords_computes
  have h := (s.pair ((t.comp a).comp BinaryRational.natWords_computes)).comp
    BinaryRational.divWords_computes
  unfold petalSingle
  simpa only [Function.comp_def] using h

theorem petal_single (m K : ℕ) (xs : List ℚ) (zs : List PetalEntry) (i : ℕ) :
    petalSingle (pairBits (petalContext m K xs zs,i.bits)) =
      BinaryRational.encode (petalCell m K xs zs i) := by
  have e : WordList.mapWith petalQuot
      (pairBits (pairBits (siftContext m (stretchRows xs),i.bits),
        WordList.encode (zs.map petalEntryWord))) =
      RationalArray.encode (zs.map (petalTerm m xs i)) := by
    simp only [WordList.mapWith_encode,List.map_map,Function.comp_def,petal_quot,
      RationalArray.encode]
  unfold siftContext at e
  simp only [petalSingle,petalContext,siftContext,discardPrefix_pairBits,extractPrefix_pairBits,
    stretch_run,e,petal_total,dist_cell,BinaryRational.addWords_pair,BinaryRational.natWords_bits,
    BinaryRational.divWords_pair,petalCell,petalAt]

theorem petal_wire (xs : List ℚ) : UnitBox.wireRow xs = RationalArray.encode xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih => rw [UnitBox.wireRow,ih]; rfl

noncomputable def petalBlock (x : Tape) :=
  let s := extractPrefix x
  let bs := extractPrefix (extractPrefix s)
  let xs := discardPrefix s
  let zs := WordList.Zip.run (pairBits (boughRun s,discardPrefix x))
  let ctx := pairBits (pairBits (WordList.lengthBits bs,xs),pairBits (limbProbe s,zs))
  WordList.mapWith petalSingle (pairBits (ctx,WordList.Indices.run xs))

noncomputable def petalBlockProgram : PolyComputes petalBlock := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have n := ((a.comp a).comp a).comp WordList.lengthBits_computes
  have xs := a.comp b
  have zs := ((a.comp boughRunProgram).pair b).comp WordList.Zip.run_computes
  have ctx := (n.pair xs).pair ((a.comp limbProbeProgram).pair zs)
  have f := (ctx.pair (xs.comp WordList.Indices.run_computes)).comp
    (WordList.mapWith_computes petalSingleProgram)
  unfold petalBlock
  simpa only [Function.comp_def] using f

theorem petal_zip (es : List (ℕ × ℕ)) (rows : List (List ℚ)) :
    WordList.Zip.run (pairBits (siftEdges es,distanceTable rows)) =
      WordList.encode ((es.zip rows).map petalEntryWord) := by
  simp only [siftEdges,distanceTable,WordList.Zip.run_encode,List.zip_map,List.map_map,
    Function.comp_def,Prod.map]
  rfl

theorem petal_block (bs : Tape) (u : ℕ) (xs : List ℚ) (rows : List (List ℚ)) :
    let zs := (sprigEdges bs u xs).zip rows
    petalBlock (pairBits (siftInput bs u xs,distanceTable rows)) =
      RationalArray.encode ((List.range xs.length).map
        (petalCell bs.length (limbCount u bs xs) xs zs)) := by
  intro zs
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have e : limbProbe (siftInput bs u xs) = (limbCount u bs xs).bits := limb_probe _ _ _
  have s : discardPrefix (siftInput bs u xs) = RationalArray.encode xs := by
    rw [siftInput,discardPrefix_pairBits,petal_wire]
  have h : extractPrefix (extractPrefix (siftInput bs u xs)) = flagWords bs := by
    rw [siftInput,extractPrefix_pairBits,extractPrefix_pairBits]
  have ids : WordList.Indices.run (RationalArray.encode xs) =
      WordList.encode ((List.range xs.length).map Nat.bits) := by
    rw [RationalArray.encode,WordList.Indices.run_encode,List.length_map]
  simp only [petalBlock,extractPrefix_pairBits,discardPrefix_pairBits,h,s,len,bough_result,
    e,petal_zip,ids,WordList.mapWith_encode,List.map_map,Function.comp_def]
  change WordList.encode ((List.range xs.length).map (fun i =>
    petalSingle (pairBits (petalContext bs.length (limbCount u bs xs) xs zs,i.bits)))) = _
  simp only [petal_single,RationalArray.encode,List.map_map,Function.comp_def]

noncomputable def petalData (x : Tape) :=
  let v := vineRead x
  let s := pairBits (extractPrefix x,extractPrefix v)
  pairBits (s,petalBlock (pairBits (s,discardPrefix v)))

noncomputable def petalDataProgram : PolyComputes petalData := by
  have a := extractPrefix_computes
  have s := a.pair (vineReadProgram.comp a)
  have f := s.pair ((s.pair (vineReadProgram.comp discardPrefix_computes)).comp petalBlockProgram)
  unfold petalData
  simpa only [Function.comp_def] using f

theorem petal_data (bs : Tape) (u : ℕ) (point : List ℚ) :
    let xs := vineParent bs.length point
    petalData (vineInput bs u point) =
      pairBits (siftInput bs u xs,RationalArray.encode (petalTransform bs u xs point)) := by
  intro xs
  have e : vineRead (vineInput bs u point) =
      pairBits (RationalArray.encode xs,distanceTable (vineRows bs u point)) := by
    rw [vineRead,vine_run]
    simp only [vineInput,extractPrefix_pairBits,discardPrefix_pairBits,vine_base,xs]
  have h : pairBits (extractPrefix (vineInput bs u point),RationalArray.encode xs) =
      siftInput bs u xs := by rw [vineInput,extractPrefix_pairBits,siftInput,petal_wire]
  rw [petalData,e,extractPrefix_pairBits,discardPrefix_pairBits,h,petal_block]
  rfl

def petalInput (bs : Tape) (Z : ℕ) (out : Tape) :=
  pairBits (pairBits (flagWords bs,trialList Z),out)

noncomputable def petalSetup (x : Tape) :=
  let v := extractPrefix x
  let bs := extractPrefix v
  let z := discardPrefix v
  let p := extractPrefix (discardPrefix x)
  let k := stemBits (WordList.lengthBits bs)
  let trials := WordList.repeatWords (pairBits (k,[]))
  let scale := stemHeavy (pairBits (k,z))
  let u := (128*value (WordList.lengthBits z)).bits
  let y := pairBits (pairBits (bs,u),(discardPrefix p).tail)
  pairBits (pairBits (trials,pairBits (scale,extractPrefix p)),petalData y)

noncomputable def petalSetupProgram : PolyComputes petalSetup := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have bs := a.comp a
  have z := a.comp b
  have p := b.comp a
  have k := (bs.comp WordList.lengthBits_computes).comp stemBitsProgram
  have trials := (k.pair (const_computes [])).comp WordList.repeatWords_computes
  have scale := (k.pair z).comp stemHeavyProgram
  have u := NatOps.mul (const_computes (128 : ℕ).bits) (z.comp WordList.lengthBits_computes)
  have y := (bs.pair u).pair ((p.comp b).comp WordOperations.tail_computes)
  have h := (trials.pair (scale.pair (p.comp a))).pair (y.comp petalDataProgram)
  unfold petalSetup
  simpa only [Function.comp_def,value_bits] using h

theorem petal_setup (bs : Tape) (Z B : ℕ) (point : List ℚ) (t : Tape) :
    let xs := vineParent bs.length point
    petalSetup (petalInput bs Z (distReply B point t)) =
      limbInput (rounds bs.length) Z B bs xs (petalTransform bs (128*Z) xs point) := by
  intro xs
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have h : WordList.lengthBits (trialList Z) = Z.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have q : WordList.repeatWords (pairBits (stemBits bs.length.bits,[])) =
      trialList (rounds bs.length) := by
    rw [WordList.repeatWords_pair,stem_rounds,trialList]
  simp only [petalSetup,petalInput,distReply,extractPrefix_pairBits,discardPrefix_pairBits,
    List.tail_cons,len,h,value_bits,q,stem_heavy,stem_rounds]
  change pairBits (_,petalData (vineInput bs (128*Z) point)) = _
  rw [petal_data,limbInput,siftInput,petal_wire (petalTransform _ _ _ _)]

/-- Output the heavy job tape together with the untouched caller reply. -/
noncomputable def petalRun (x : Tape) :=
  pairBits (limbRun (petalSetup x),discardPrefix x)

noncomputable def petalProgram : PolyComputes petalRun :=
  (petalSetupProgram.comp limbProgram).pair discardPrefix_computes

theorem petal_time (bs : Tape) (Z : ℕ) (out : Tape) :
    let input := petalInput bs Z out
    Nonempty (Turing.TM2OutputsInTime petalProgram.program.machine input
      (some (petalRun input)) (petalProgram.time.eval (16*bs.length+4*Z+3+out.length))) := by
  intro input
  have e : input.length = 16*bs.length+4*Z+3+out.length := by
    simp only [input,petalInput,pairBits_length,spool_mask,trial_size]
    omega
  rw [← e]
  exact ⟨petalProgram.outputs input⟩

theorem petal_reply (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (Z B : ℕ) (H : Finset (Fin n)) (t : Tape)
    (src : ∃ w : Query (Fin n), petalTransform (packedMask H) (128*Z)
      (denseRows (slotQuery r x fee)) (List.ofFn x) = denseRows w) :
    let bs := packedMask H
    let out := UnitBox.wirePair (UnitBox.pointWord B x) t
    let xs := denseRows (slotQuery r x fee)
    petalRun (petalInput bs Z out) = pairBits (limbRecord (rounds n) Z B bs xs
      (petalTransform bs (128*Z) xs (List.ofFn x)),out) := by
  intro bs out xs
  have len : bs.length = n := by simp [bs,packedMask]
  have e : vineParent bs.length (List.ofFn x) = xs := by
    rw [len]
    exact root_cells r x fee
  have h : discardPrefix (petalInput bs Z out) = out := discardPrefix_pairBits _ _
  rw [petalRun,h]
  have a : petalSetup (petalInput bs Z out) =
      limbInput (rounds n) Z B bs xs (petalTransform bs (128*Z) xs (List.ofFn x)) := by
    unfold out
    rw [← dist_reply,petal_setup,e,len]
  rw [a,limb_run _ _ _ H _ _ (fun _ => src)]

theorem petal_machine_root (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) (t out : Tape)
    (run : UnitBox.RootResult (UnitBox.graphKeys (List.finRange n) G.pos G.neg r n) t out) :
    let vs := List.finRange n
    (out = UnitBox.wirePair [] t ∧ cluster G r = id) ∨
    ∃ B ≤ n, ∃ x : Fin (boxCols vs r).length → ℚ,
      roundArray vs (UnitBox.pointTable vs r x) B r = cluster G r ∧
      ∀ fee : Col (Fin n) → ℕ, out = UnitBox.wirePair (UnitBox.pointWord B x)
        (UnitBox.wireRow (denseRows (slotQuery r x fee)) ++ false::t) ∧
      ∀ (S : Finset (Fin n)) (K Z : ℕ),
        let a := nodeTask (slotQuery r x fee) S B r K Z
        ∃ H : Finset (Fin n),
          Nonempty (Turing.TM2OutputsInTime petalProgram.program.machine
            (petalInput (packedMask H) Z out)
            (some (pairBits ((UnitBox.wireSplit a.v).2,out)))
            (petalProgram.time.eval (16*n+4*Z+3+out.length))) := by
  intro vs
  rcases petal_root G r hr t out run with h | ⟨B,hB,x,eq,reply⟩
  · exact Or.inl h
  · refine Or.inr ⟨B,hB,x,eq,fun fee => ⟨(reply fee).1,?_⟩⟩
    intro S K Z a
    obtain ⟨H,src,jobs⟩ := (reply fee).2 S K Z
    have k : a.k = rounds n := congrArg Prod.fst (startWord_spec n r).1
    have h : petalRun (petalInput (packedMask H) Z out) =
        pairBits ((UnitBox.wireSplit a.v).2,out) := by
      rw [(reply fee).1,petal_reply r x fee Z B H _ src,← jobs,← k]
      rfl
    have machine := petal_time (packedMask H) Z out
    dsimp only at machine
    rw [h,show (packedMask H).length = n by simp [packedMask]] at machine
    exact ⟨H,machine⟩


#print axioms petal_budget
#print axioms petalOp
#print axioms petalOpProgram
#print axioms petal_acc
#print axioms petalTotal
#print axioms petalTotalProgram
#print axioms petal_total
#print axioms petalChoose
#print axioms petalChooseProgram
#print axioms petalWeight
#print axioms petalWeightProgram
#print axioms petal_weight
#print axioms petalEntryWord
#print axioms petalQuot
#print axioms petalQuotProgram
#print axioms petal_quot
#print axioms petalContext
#print axioms petalSingle
#print axioms petalSingleProgram
#print axioms petal_single
#print axioms petal_wire
#print axioms petalBlock
#print axioms petalBlockProgram
#print axioms petal_zip
#print axioms petal_block
#print axioms petalData
#print axioms petalDataProgram
#print axioms petal_data
#print axioms petalInput
#print axioms petalSetup
#print axioms petalSetupProgram
#print axioms petal_setup
#print axioms petalRun
#print axioms petalProgram
#print axioms petal_time
#print axioms petal_reply
#print axioms petal_machine_root
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
