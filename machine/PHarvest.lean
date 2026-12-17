import PSprout
import CorrelationClustering.AstraDeviceHarvestGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

noncomputable def harvestCode (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let n := extractPrefix (extractPrefix v)
  let q := discardPrefix (extractPrefix v)
  let row := extractPrefix (discardPrefix v)
  let ids := discardPrefix (discardPrefix v)
  let ctx := pairBits (q,pairBits (pairBits (n,i),row))
  WordList.Find.run nearBit (pairBits (ctx,ids))

noncomputable def harvestCodeProgram : PolyComputes harvestCode := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have w := a.comp a
  have z := a.comp b
  have n := w.comp a
  have idx := (n.pair b).pair (z.comp a)
  have ctx := (w.comp b).pair idx
  have y := (ctx.pair (z.comp b)).comp (WordList.Find.run_computes nearProgram)
  simpa only [harvestCode,Function.comp_def] using y

theorem harvest_code (n x : ℕ) (q : ℚ) (xs : List ℚ) (cs : List ℕ) :
    harvestCode (pairBits (labelContext n q xs cs,x.bits)) =
      WordList.Find.optionEncode ((localChoice n x q xs cs).map Nat.bits) := by
  simp only [harvestCode,labelContext,discardPrefix_pairBits,extractPrefix_pairBits,addrWords,
    WordList.Find.run_encode,List.find?_map,Function.comp_def,localChoice]
  simp only [← show oneIndex n x xs = pairBits (pairBits (n.bits,x.bits),RationalArray.encode xs)
    from rfl,near_bit]


theorem harvest_same (x y : Option ℕ) :
    natEq (pairBits (WordList.Find.optionEncode (x.map Nat.bits),
      WordList.Find.optionEncode (y.map Nat.bits))) = decide (x = y) := by
  cases x <;> cases y <;>
    simp [natEq,WordList.Find.optionEncode,value,value_bits]
  omega

def harvestKey (bs : Tape) (j u : ℕ) (xs : List ℚ) (cs : List ℕ) :=
  pairBits (flagWords bs,labelContext bs.length ((j : ℚ)/u) xs cs)

noncomputable def harvestBit (x : Tape) :=
  let v := extractPrefix x
  let k := extractPrefix v
  let t := discardPrefix k
  let a := harvestCode (pairBits (t,discardPrefix x))
  let b := harvestCode (pairBits (t,discardPrefix v))
  if flagTest (pairBits (extractPrefix k,discardPrefix x)) then [natEq (pairBits (a,b))]
  else [false]

noncomputable def harvestBitProgram : PolyComputes harvestBit := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have k := a.comp a
  have t := k.comp b
  have l := (t.pair b).comp harvestCodeProgram
  have r := (t.pair (a.comp b)).comp harvestCodeProgram
  have h := (((k.comp a).pair b).comp flagTestProgram).cond
    ((l.pair r).comp natEq_computes) (const_computes [false])
  simpa only [harvestBit,Function.comp_def] using h

theorem harvest_bit (bs : Tape) (j u : ℕ) (xs : List ℚ) (cs : List ℕ) (x y : ℕ) :
    let f := fun i => localChoice bs.length i ((j : ℚ)/u) xs cs
    harvestBit (pairBits (pairBits (harvestKey bs j u xs cs,x.bits),y.bits)) =
      [bs[y]?.getD false && decide (f y = f x)] := by
  intro f
  simp only [harvestBit,harvestKey,discardPrefix_pairBits,extractPrefix_pairBits,
    flag_test,harvest_code,harvest_same]
  cases bs[y]?.getD false <;> simp [f]

noncomputable def harvestCell (x : Tape) :=
  WordList.mapWith harvestBit (pairBits (x,WordList.Indices.run (extractPrefix (extractPrefix x))))

noncomputable def harvestCellProgram : PolyComputes harvestCell := by
  have a := extractPrefix_computes
  have p := (id_computes.pair ((a.comp a).comp WordList.Indices.run_computes)).comp
    (WordList.mapWith_computes harvestBitProgram)
  simpa only [harvestCell,Function.comp_def,id_eq] using p

theorem harvest_cell (bs : Tape) (j u : ℕ) (xs : List ℚ) (cs : List ℕ) (x : ℕ) :
    let f := fun i => localChoice bs.length i ((j : ℚ)/u) xs cs
    harvestCell (pairBits (harvestKey bs j u xs cs,x.bits)) = flagWords (harvestClass bs f x) := by
  intro f
  have h : extractPrefix (harvestKey bs j u xs cs) = flagWords bs := by
    rw [harvestKey,extractPrefix_pairBits]
  simp only [harvestCell,extractPrefix_pairBits,h,flagWords,WordList.Indices.run_encode,
    List.length_map,WordList.mapWith_encode,List.map_map,Function.comp_def,harvest_bit,harvestClass,f]

def harvestList (ms : List Tape) := WordList.encode (ms.map flagWords)

theorem harvest_list (bs ts : Tape) (j u : ℕ) (xs : List ℚ) (cs : List ℕ) :
    WordList.mapWith harvestCell (pairBits (harvestKey bs j u xs cs,
      selectVertices (flagWords (sweepFlags false ts j u xs cs)))) =
      harvestList (harvestRow bs ts j u xs cs) := by
  simp only [select_vertices,addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,
    harvest_cell,harvestList,harvestRow]

def harvestState (a : Tape × List Tape) := pairBits (flagWords a.1,harvestList a.2)

noncomputable def harvestPack (x : Tape) :=
  let v := discardPrefix x
  let d := extractPrefix v
  let t := extractPrefix (discardPrefix v)
  let is := WordList.Indices.run t
  let g := pairBits (t,pairBits (rectPivots d,rectContext d))
  let masks := fun b => WordList.mapWith (sweepCell b) (pairBits (g,is))
  let key := pairBits (extractPrefix x,sweepTag v)
  let jobs := WordList.mapWith harvestCell (pairBits (key,selectVertices (masks false)))
  pairBits (masks true,discardPrefix (discardPrefix v) ++ jobs)

noncomputable def harvestPackProgram : PolyComputes harvestPack := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have d := b.comp a
  have t := (b.comp b).comp a
  have is := t.comp WordList.Indices.run_computes
  have g := t.pair ((d.comp rectPivotsProgram).pair (d.comp rectContextProgram))
  have f := fun k => (g.pair is).comp (WordList.mapWith_computes (sweepCellProgram k))
  have key := a.pair (b.comp sweepTagProgram)
  have jobs := (key.pair ((f false).comp selectProgram)).comp (WordList.mapWith_computes harvestCellProgram)
  have h := (f true).pair (((b.comp b).comp b).append jobs)
  simpa only [harvestPack,Function.comp_def] using h

theorem harvest_pack (m u : ℕ) (bs ts : Tape) (xs : List ℚ) (z : List Tape) (len : bs.length = ts.length) :
    let d := rectInput bs.length m u 1 2 (flagPoints bs) (flagPoints ts) xs
    let r := harvestRound m u bs ts xs
    harvestPack (pairBits (flagWords bs,pairBits (d,harvestState (ts,z)))) =
      harvestState (r.1,z ++ r.2) := by
  intro d r
  let j := winningTick (rectScores bs.length m u 1 2 (flagPoints bs) (flagPoints ts) xs)
  let cs := rectOrder bs.length j u (flagPoints bs) (flagPoints ts) xs
  have is : WordList.Indices.run (flagWords ts) = addrWords (List.range ts.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  have tag : sweepTag (pairBits (d,harvestState (ts,z))) = labelContext bs.length ((j : ℚ)/u) xs cs := by
    simp only [sweepTag,harvestState,extractPrefix_pairBits,discardPrefix_pairBits,d,
      rect_judge,rect_pivots,flagWords,WordList.lengthBits_encode,List.length_map]
    simp only [rectInput,discardPrefix_pairBits,extractPrefix_pairBits,value_bits,← len]
    rfl
  have g : pairBits (flagWords ts,pairBits (rectPivots d,rectContext d)) =
      gateContext ts j u (flagPoints bs) xs cs := by
    rw [gateContext,← len]
    unfold d
    rw [rect_pivots,rect_context]
  have masks (b : Bool) : WordList.mapWith (sweepCell b)
      (pairBits (gateContext ts j u (flagPoints bs) xs cs,addrWords (List.range ts.length))) =
      flagWords (sweepFlags b ts j u xs cs) := by
    simp only [addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,sweep_cell,
      sweepFlags,flagWords]
  have key : pairBits (flagWords bs,labelContext bs.length ((j : ℚ)/u) xs cs) =
      harvestKey bs j u xs cs := rfl
  rw [harvestPack,extractPrefix_pairBits,discardPrefix_pairBits,tag,key]
  simp only [harvestState,discardPrefix_pairBits,extractPrefix_pairBits,is,g,masks,harvest_list]
  change _ = pairBits (flagWords (sweepFlags true ts j u xs cs),
    harvestList (z ++ harvestRow bs ts j u xs cs))
  simp only [harvestList,List.map_append,WordList.encode_append]

noncomputable def harvestOp (x : Tape) :=
  let v := extractPrefix x
  let a := discardPrefix (discardPrefix x)
  let t := extractPrefix a
  let us := selectVertices (extractPrefix (discardPrefix v))
  let row := discardPrefix (discardPrefix v)
  let idx := pairBits (WordList.lengthBits t,us)
  let z := pairBits (idx,pairBits (selectVertices t,row))
  let d := pairBits (pairBits ((1 : ℕ).bits,(2 : ℕ).bits),pairBits (extractPrefix v,z))
  harvestPack (pairBits (extractPrefix (discardPrefix v),pairBits (d,a)))

noncomputable def harvestOpProgram : PolyComputes harvestOp := by
  have v := extractPrefix_computes
  have b := discardPrefix_computes
  have a := b.comp b
  have t := a.comp v
  have us := ((v.comp b).comp v).comp selectProgram
  have idx := (t.comp WordList.lengthBits_computes).pair us
  have z := idx.pair ((t.comp selectProgram).pair ((v.comp b).comp b))
  have d := (const_computes (pairBits ((1 : ℕ).bits,(2 : ℕ).bits))).pair ((v.comp v).pair z)
  have h := (((v.comp b).comp v).pair (d.pair a)).comp harvestPackProgram
  simpa only [harvestOp,Function.comp_def] using h

theorem harvest_step (k L : ℕ) (bs ts : Tape) (xs : List ℚ) (z : List Tape) (w : Tape) (h : bs.length = ts.length) :
    let r := harvestRound (2*k) L bs ts xs
    WordList.Fold.operation harvestOp (spoolContext k L bs xs) (harvestState (ts,z)) w =
      harvestState (r.1,z ++ r.2) := by
  dsimp only
  rw [← harvest_pack _ _ _ _ _ _ h]
  have len : WordList.lengthBits (flagWords ts) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map,h]
  simp only [WordList.Fold.operation,harvestOp,spoolContext,harvestState,extractPrefix_pairBits,
    discardPrefix_pairBits,select_vertices,len,rectInput,vertexInput]

theorem harvest_fold (read : Query (Fin n)) (U T : Finset (Fin n)) (k L : ℕ) (ws : List Tape) (z : List Tape) :
    let bs := packedMask U
    let xs := stretchRows (denseRows read)
    let a := (packedMask T,z)
    ws.foldl (WordList.Fold.operation harvestOp (spoolContext k L bs xs)) (harvestState a) =
      harvestState (harvestRounds k L bs xs ws.length a) := by
  induction ws generalizing T z with
  | nil => rfl
  | cons w ws ih =>
    have h : (packedMask U).length = (packedMask T).length := by simp [packedMask]
    dsimp only
    rw [List.foldl_cons,harvest_step _ _ _ _ _ _ _ h,List.length_cons,harvestRounds,harvest_round]
    exact ih _ _

#print axioms harvestCode
#print axioms harvestCodeProgram
#print axioms harvest_code
#print axioms harvest_same
#print axioms harvestKey
#print axioms harvestBit
#print axioms harvestBitProgram
#print axioms harvest_bit
#print axioms harvestCell
#print axioms harvestCellProgram
#print axioms harvest_cell
#print axioms harvestList
#print axioms harvest_list
#print axioms harvestState
#print axioms harvestPack
#print axioms harvestPackProgram
#print axioms harvest_pack
#print axioms harvestOp
#print axioms harvestOpProgram
#print axioms harvest_step
#print axioms harvest_fold
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
