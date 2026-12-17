import PTwig
import CorrelationClustering.AstraDeviceBudActual

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

/-- Keep each certified address next to its class before deduplicating child calls. -/
noncomputable def budCell (x : Tape) := pairBits (discardPrefix x,harvestCell x)

noncomputable def budCellProgram : PolyComputes budCell :=
  discardPrefix_computes.pair harvestCellProgram

def budRow (bs ts : Tape) (j u : ℕ) (xs : List ℚ) (cs : List ℕ) :=
  let f := fun y => localChoice bs.length y ((j : ℚ)/u) xs cs
  (flagPoints (sweepFlags false ts j u xs cs)).map fun i => (i,harvestClass bs f i)

theorem bud_list (bs ts : Tape) (j u : ℕ) (xs : List ℚ) (cs : List ℕ) :
    WordList.mapWith budCell (pairBits (harvestKey bs j u xs cs,
      selectVertices (flagWords (sweepFlags false ts j u xs cs)))) =
      twigPairs (budRow bs ts j u xs cs) := by
  simp only [select_vertices,addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,
    budCell,discardPrefix_pairBits,harvest_cell,twigPairs,budRow]

def budState (a : Tape × List (ℕ × Tape)) := pairBits (flagWords a.1,twigPairs a.2)

noncomputable def budPack (x : Tape) :=
  let v := discardPrefix x
  let d := extractPrefix v
  let t := extractPrefix (discardPrefix v)
  let is := WordList.Indices.run t
  let g := pairBits (t,pairBits (rectPivots d,rectContext d))
  let masks := fun b => WordList.mapWith (sweepCell b) (pairBits (g,is))
  let key := pairBits (extractPrefix x,sweepTag v)
  let jobs := WordList.mapWith budCell (pairBits (key,selectVertices (masks false)))
  pairBits (masks true,discardPrefix (discardPrefix v) ++ jobs)

noncomputable def budPackProgram : PolyComputes budPack := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have d := b.comp a
  have t := (b.comp b).comp a
  have is := t.comp WordList.Indices.run_computes
  have g := t.pair ((d.comp rectPivotsProgram).pair (d.comp rectContextProgram))
  have f := fun k => (g.pair is).comp (WordList.mapWith_computes (sweepCellProgram k))
  have key := a.pair (b.comp sweepTagProgram)
  have jobs := (key.pair ((f false).comp selectProgram)).comp (WordList.mapWith_computes budCellProgram)
  have h := (f true).pair (((b.comp b).comp b).append jobs)
  simpa only [budPack,Function.comp_def] using h

theorem bud_pack (m u : ℕ) (bs ts : Tape) (xs : List ℚ) (z : List (ℕ × Tape)) (len : bs.length = ts.length) :
    let d := rectInput bs.length m u 1 2 (flagPoints bs) (flagPoints ts) xs
    let r := twigRound m u bs ts xs
    budPack (pairBits (flagWords bs,pairBits (d,budState (ts,z)))) =
      budState (r.1,z ++ r.2) := by
  intro d r
  let j := winningTick (rectScores bs.length m u 1 2 (flagPoints bs) (flagPoints ts) xs)
  let cs := rectOrder bs.length j u (flagPoints bs) (flagPoints ts) xs
  have is : WordList.Indices.run (flagWords ts) = addrWords (List.range ts.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  have tag : sweepTag (pairBits (d,budState (ts,z))) = labelContext bs.length ((j : ℚ)/u) xs cs := by
    simp only [sweepTag,budState,extractPrefix_pairBits,discardPrefix_pairBits,d,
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
  rw [budPack,extractPrefix_pairBits,discardPrefix_pairBits,tag,key]
  simp only [budState,discardPrefix_pairBits,extractPrefix_pairBits,is,g,masks,bud_list]
  change _ = pairBits (flagWords (sweepFlags true ts j u xs cs),
    twigPairs (z ++ budRow bs ts j u xs cs))
  simp only [twigPairs,List.map_append,WordList.encode_append]

noncomputable def budOp (x : Tape) :=
  let v := extractPrefix x
  let a := discardPrefix (discardPrefix x)
  let t := extractPrefix a
  let us := selectVertices (extractPrefix (discardPrefix v))
  let row := discardPrefix (discardPrefix v)
  let idx := pairBits (WordList.lengthBits t,us)
  let z := pairBits (idx,pairBits (selectVertices t,row))
  let d := pairBits (pairBits ((1 : ℕ).bits,(2 : ℕ).bits),pairBits (extractPrefix v,z))
  budPack (pairBits (extractPrefix (discardPrefix v),pairBits (d,a)))

noncomputable def budOpProgram : PolyComputes budOp := by
  have v := extractPrefix_computes
  have b := discardPrefix_computes
  have a := b.comp b
  have t := a.comp v
  have us := ((v.comp b).comp v).comp selectProgram
  have idx := (t.comp WordList.lengthBits_computes).pair us
  have z := idx.pair ((t.comp selectProgram).pair ((v.comp b).comp b))
  have d := (const_computes (pairBits ((1 : ℕ).bits,(2 : ℕ).bits))).pair ((v.comp v).pair z)
  have h := (((v.comp b).comp v).pair (d.pair a)).comp budPackProgram
  simpa only [budOp,Function.comp_def] using h

theorem bud_step (k L : ℕ) (bs ts : Tape) (xs : List ℚ) (z : List (ℕ × Tape)) (w : Tape) (h : bs.length = ts.length) :
    let r := twigRound (2*k) L bs ts xs
    WordList.Fold.operation budOp (spoolContext k L bs xs) (budState (ts,z)) w =
      budState (r.1,z ++ r.2) := by
  dsimp only
  rw [← bud_pack _ _ _ _ _ _ h]
  have len : WordList.lengthBits (flagWords ts) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map,h]
  simp only [WordList.Fold.operation,budOp,spoolContext,budState,extractPrefix_pairBits,
    discardPrefix_pairBits,select_vertices,len,rectInput,vertexInput]

theorem bud_fold (read : Query (Fin n)) (U T : Finset (Fin n)) (k L : ℕ) (ws : List Tape) (z : List (ℕ × Tape)) :
    let bs := packedMask U
    let xs := stretchRows (denseRows read)
    let a := (packedMask T,z)
    ws.foldl (WordList.Fold.operation budOp (spoolContext k L bs xs)) (budState a) =
      budState (twigRounds k L bs xs ws.length a) := by
  induction ws generalizing T z with
  | nil => rfl
  | cons w ws ih =>
    have h : (packedMask U).length = (packedMask T).length := by simp [packedMask]
    dsimp only
    rw [List.foldl_cons,bud_step _ _ _ _ _ _ _ h,List.length_cons,twigRounds,twig_round]
    exact ih _ _

def budInput (k L : ℕ) (bs ts : Tape) (xs : List ℚ) :=
  WordList.Fold.pack (trialList k) (spoolContext k L bs xs) (budState (ts,[]))

noncomputable def budRun (x : Tape) := discardPrefix (WordList.Fold.run budOp spoolLimit x)

noncomputable def budProgram : PolyComputes budRun :=
  (WordList.Fold.run_computes budOpProgram spoolLimit).comp discardPrefix_computes

theorem bud_loop (read : Query (Fin n)) (U T : Finset (Fin n)) (k L : ℕ) :
    let bs := packedMask U
    let ts := packedMask T
    let xs := stretchRows (denseRows read)
    budRun (budInput k L bs ts xs) = twigPairs (twigRounds k L bs xs k (ts,[])).2 := by
  intro bs ts xs
  let ws : List Tape := List.replicate k []
  let ctx := spoolContext k L bs xs
  let a := budState (ts,[])
  let c := (WordList.Fold.pack (WordList.encode ws) ctx a).length
  have ha : a.length = 2*(4*n)+1 := by
    simp [a,budState,pairBits_length,spool_mask,ts,packedMask,twigPairs,WordList.encode]
  have hw : (WordList.encode ws).length = 2*k := trial_size k
  have hc : c = 2*(WordList.encode ws).length + 2*ctx.length + a.length + 2 :=
    WordList.Fold.length_pack _ _ _
  have bound (i : ℕ) :
      ((ws.take i).foldl (WordList.Fold.operation budOp ctx) a).length ≤ 24*(c+1)^3 := by
    have hj : (ws.take i).length ≤ c := by rw [List.length_take]; simp only [ws,List.length_replicate]; omega
    have hn : n ≤ c := by omega
    have hs := bud_prefix read U T k L (ws.take i).length [] (by simp)
    rw [bud_fold read U T k L (ws.take i) [],budState,pairBits_length,spool_mask,hs.1]
    let ms := (twigRounds k L bs xs (ws.take i).length (ts,[])).2
    have e := WordList.encode_le_bound
        (ms.map fun t => pairBits (t.1.bits,flagWords t.2)) (2*n+1+4*n) (by
      intro w hw
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
      obtain ⟨lt,len⟩ := hs.2.2 t ht
      rw [pairBits_length,spool_mask,len]
      dsimp only
      have := WordList.Indices.bits_length_le t.1
      omega)
    rw [List.length_map] at e
    have hl : ms.length ≤ (ws.take i).length*n := by simpa only [List.length_nil,zero_add] using hs.2.1
    refine le_trans (Nat.add_le_add_left (e.trans (Nat.mul_le_mul_right _ hl)) _) ?_
    exact bud_cap hj hn
  have lim : 2*(WordList.encode ws).length+2*ctx.length+24*(c+1)^3+2 ≤ spoolLimit.eval c := by
    simp only [spoolLimit,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_one]
    omega
  change discardPrefix (WordList.Fold.run budOp spoolLimit
    (WordList.Fold.pack (WordList.encode ws) ctx a)) = _
  rw [WordList.Fold.run_encode budOp spoolLimit ctx a ws _ bound lim]
  unfold ctx a bs ts xs
  rw [bud_fold read U T k L ws [],budState,discardPrefix_pairBits]
  simp only [ws,List.length_replicate]

noncomputable def budFeed (x : Tape) :=
  let v := extractPrefix x
  let k := extractPrefix v
  let q := discardPrefix v
  let d := denseLift (discardPrefix x)
  let data := discardPrefix (flagData d)
  let xs := (discardPrefix (extractPrefix data)).tail
  let us := keepWords d
  let Z := WordList.lengthBits (extractPrefix (discardPrefix (discardPrefix d)))
  let h := (32768 * value Z).bits
  let ts := peripheryRun (pairBits (pairBits (h,discardPrefix q),pairBits (us,xs)))
  let ctx := pairBits (pairBits (k ++ k,extractPrefix q),pairBits (us,xs))
  pairBits (us,budRun (WordList.Fold.pack k ctx (pairBits (ts,[]))))

noncomputable def budFeedProgram : PolyComputes budFeed := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have k := a.comp a
  have q := a.comp b
  have d := b.comp denseLiftProgram
  have data := (d.comp flagDataProgram).comp b
  have xs := ((data.comp a).comp b).comp WordOperations.tail_computes
  have row := (d.comp keepWordsProgram).pair xs
  have Z := (((d.comp b).comp b).comp a).comp WordList.lengthBits_computes
  have h := NatOps.mul (const_computes (32768 : ℕ).bits) Z
  have ts := ((h.pair (q.comp b)).pair row).comp peripheryProgram
  have ctx := ((k.append k).pair (q.comp a)).pair row
  have p := (d.comp keepWordsProgram).pair ((WordList.Fold.pack_computes k ctx (ts.pair (const_computes []))).comp budProgram)
  simpa only [budFeed,Function.comp_def,value_bits] using p

theorem bud_feed (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    budFeed (sproutSeed k L M (denseRequest k K Z (packedMask S) (denseRows read))) =
      let r := budPass k K Z L M (packedMask S) (stretchRows (denseRows read))
      pairBits (flagWords r.1,twigPairs r.2) := by
  let xs := stretchRows (denseRows read)
  let bs := packedMask S
  let us := localRemain k K Z bs xs
  let ts := peripheryMask us (256*(128*Z)) M xs
  have dup : trialList k ++ trialList k = trialList (2*k) := by
    rw [trialList,trialList,← WordList.encode_append,← List.replicate_add,two_mul]
  have z : WordList.lengthBits (trialList Z) = Z.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have d : 32768 * Z = 256*(128*Z) := by ring
  simp only [budFeed,sproutSeed,discardPrefix_pairBits,extractPrefix_pairBits,dense_lift,keep_words,dup]
  simp only [flagData,flagRequest,distReply,discardPrefix_pairBits,extractPrefix_pairBits,
    List.tail_cons,z,value_bits,d]
  change pairBits (flagWords us,budRun (WordList.Fold.pack (trialList k) (spoolContext k L us xs)
    (pairBits (peripheryRun (peripheryInput us (256*(128*Z)) M xs),[])))) = _
  rw [periphery_run]
  change pairBits (flagWords us,budRun (budInput k L us ts xs)) =
    pairBits (flagWords us,twigPairs (twigRounds k L us xs k (ts,[])).2)
  unfold ts us bs xs
  rw [gate_grid read S k K Z L M,periphery_mask,bud_loop]


def budLabels (rows : TwigData) := WordList.encode ((rows.map Prod.snd).map twigIds)

noncomputable def budJoin (x : Tape) :=
  let v := extractPrefix x
  let p := budFeed v
  let rows := WordList.Zip.run (pairBits (cullFeed v,discardPrefix x))
  pairBits (extractPrefix p,pairBits (discardPrefix p,rows))

noncomputable def budJoinProgram : PolyComputes budJoin := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have p := a.comp budFeedProgram
  have rows := ((a.comp cullFeedProgram).pair b).comp WordList.Zip.run_computes
  have h := (p.comp a).pair ((p.comp b).pair rows)
  simpa only [budJoin,Function.comp_def] using h

theorem bud_table (ms : List Tape) (rows : TwigData)
    (h : ms.zip (rows.map Prod.snd) = rows) :
    WordList.Zip.run (pairBits (harvestList ms,budLabels rows)) = twigTable rows := by
  rw [harvestList,budLabels,WordList.Zip.run_encode,List.zip_map,h]
  simp only [twigTable,List.map_map,Function.comp_def,Prod.map]

theorem bud_join (w : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask w S B r K Z
    let L := (scaleWord a.k Z).1.2.1
    let M := min (thresholdWord B Z 1).1 n
    let rows := budRows w S B r K Z
    budJoin (pairBits (sproutSeed a.k L M (sheetDense a),budLabels rows)) =
      twigSource w S B r K Z := by
  intro a L M rows
  have e : sheetDense a = denseRequest a.k K Z (packedMask S) (denseRows w) := rfl
  have z : (cullMasks a.k K Z L M (packedMask S) (stretchRows (denseRows w))).zip
      (rows.map Prod.snd) = rows := bud_rows w S B r K Z
  simp only [budJoin,extractPrefix_pairBits,discardPrefix_pairBits,e,bud_feed,cull_feed,bud_table _ _ z]
  unfold M
  rw [bud_grid]
  simp only [extractPrefix_pairBits,discardPrefix_pairBits]
  rfl

/-- Only the label vectors need to pass across the child boundary. -/
theorem bud_shrink (rows : TwigData) : (budLabels rows).length ≤ (twigTable rows).length := by
  induction rows with
  | nil => exact le_rfl
  | cons r rs ih =>
    simp only [budLabels,twigTable,List.map_cons,WordList.encode,WordList.length_cons,pairBits_length] at ih ⊢
    omega

noncomputable def budRestore (x : Tape) :=
  let c := discardPrefix x
  let v := extractPrefix c
  let h := extractPrefix v
  let l := extractPrefix (discardPrefix h)
  let s := pairBits (pairBits (extractPrefix h,pairBits (WordList.lengthBits l,discardPrefix c)),
    discardPrefix v)
  let d := extractPrefix x
  let u := discardPrefix d
  let t := extractPrefix u
  let p := extractPrefix t
  let y := budJoin (pairBits (s,extractPrefix p))
  let a := pairBits (pairBits (y,discardPrefix p),discardPrefix t)
  pairBits (pairBits (extractPrefix d,pairBits (a,discardPrefix u)),c)

noncomputable def budRestoreProgram : PolyComputes budRestore := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have v := b.comp a
  have h := v.comp a
  have l := (h.comp b).comp a
  have q := (l.comp WordList.lengthBits_computes).pair (b.comp b)
  have s := ((h.comp a).pair q).pair (v.comp b)
  have u := a.comp b
  have t := u.comp a
  have p := t.comp a
  have y := (s.pair (p.comp a)).comp budJoinProgram
  have z := (y.pair (p.comp b)).pair (t.comp b)
  have f := ((a.comp a).pair (z.pair (u.comp b))).pair b
  simpa only [budRestore,Function.comp_def] using f

theorem bud_restore (a : NodeTask) (L B M D : ℕ) (x y : Tape) (ys : List ℚ)
    (h : budJoin (pairBits (sproutSeed a.k L M (sheetDense a),x)) = y) :
    budRestore (twigRequest a (L,B,M,D,x,ys)) = twigRequest a (L,B,M,D,y,ys) := by
  have eq : WordList.lengthBits (trialList L) = L.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  unfold sproutSeed at h
  simp only [budRestore,twigRequest,sproutContext,extractPrefix_pairBits,discardPrefix_pairBits,eq,h]

def budArgs (w : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) (ys : List ℚ) : LimbArgs :=
  let L := (scaleWord (startWord n r).1.1 Z).1.2.1
  let M := (thresholdWord B Z 1).1
  (L,min B n,min M n,min B n,budLabels (budRows w S B r K Z),ys)

def budValid (a : NodeTask) (i : LimbArgs) :=
  ∃ (m : ℕ) (w : Query (Fin m)) (S : Finset (Fin m)) (B r K Z : ℕ) (ys : List ℚ),
    a = nodeTask w S B r K Z ∧ i = budArgs w S B r K Z ys ∧
    limbJoin (twigExpand (budRestore (twigRequest a i))) =
      cullRequest a (i.1,i.2.1,i.2.2.1,(UnitBox.wireSplit a.v).2) ∧
    sproutValid a (cullData a i.1 i.2.1 i.2.2.1 (UnitBox.wireSplit a.v).2)

theorem bud_size (w : Query (Fin n)) (S : Finset (Fin n)) (B r K Z c : ℕ) (hn : n ≤ c) :
    (budLabels (budRows w S B r K Z)).length ≤ twigCap.eval c := by
  apply (bud_shrink _).trans
  refine le_trans ?_ (twig_source w S B r K Z c hn)
  unfold twigSource twigInput budRows
  simp only [pairBits_length]
  omega

theorem bud_supply (G : SignedGraph (Fin n)) (w : Query (Fin n)) (S : Finset (Fin n))
    (D r K Z : ℕ) (ha : nodeTask w S D r K Z ∈ runTasks G r) :
    let a := nodeTask w S D r K Z
    let L := (scaleWord a.k Z).1.2.1
    let B := min D n
    let M := min (thresholdWord D Z 1).1 n
    let jobs := (UnitBox.wireSplit a.v).2
    ∃ ys, let i := budArgs w S D r K Z ys
          limbJoin (twigExpand (budRestore (twigRequest a i))) = cullRequest a (L,B,M,jobs) ∧
          (twigRequest a i).length ≤ twigBound.eval (nodeCap a) := by
  intro a L B M jobs
  have ok : sproutValid a (cullData a L B M jobs) := (bud_actual w S D r K Z).1
  have h := repack_run G r a ha
  have len := (cull_length a (L,B,M,jobs)).trans (sprout_length a _ h ok)
  obtain ⟨hk,_,_,hj⟩ := sprout_valid a _ ok
  have j : jobs.length ≤ nodeCap a := by
    change jobs.length ≤ a.v.length at hj
    unfold nodeCap bundleCap
    omega
  have hn : n ≤ nodeCap a := by
    have e : a.bs.length = n := by
      change (packedMask S).length = n
      simp [packedMask]
    unfold nodeCap bundleCap denseCap flagCap
    omega
  have z : a.Z ≤ nodeCap a := by unfold nodeCap bundleCap denseCap flagCap; omega
  have q : (UnitBox.wireRow a.qs).length ≤ nodeCap a := by unfold nodeCap bundleCap denseCap flagCap; omega
  obtain ⟨H,ys,mask,eq,b⟩ := twig_machine w S D r K Z
  let x := budLabels (budRows w S D r K Z)
  refine ⟨ys,?_,?_⟩
  · change limbJoin (twigExpand (budRestore (twigRequest a (L,B,M,B,x,ys)))) = _
    rw [bud_restore _ _ _ _ _ _ _ _ (bud_join w S D r K Z),
      twig_expand _ _ _ _ _ _ _ _ mask]
    simp only [limbJoin,limbRequest,extractPrefix_pairBits,discardPrefix_pairBits,cullRequest]
    exact congrArg (fun y => pairBits (sproutContext a L B,pairBits (M.bits,y))) eq
  · change (twigRequest a (L,B,M,B,x,ys)).length ≤ _
    have hx : x.length ≤ twigCap.eval (nodeCap a) := bud_size w S D r K Z _ hn
    have r := limb_length _ _ B _ [] _ _ hk z ((min_le_right D n).trans hn) (Nat.zero_le _) q (b.trans j)
    simp only [twigRequest,cullRequest,pairBits_length,twigBound,limbCap,Polynomial.eval_mul,
      Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_X,
      Polynomial.eval_one,limbInput,spool_mask,List.length_nil] at len r ⊢
    omega

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def budBatchProgram :
    PolyComputes (((((((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) ∘ sproutMake) ∘ cullMake) ∘ limbJoin) ∘ twigExpand) ∘ budRestore) :=
  budRestoreProgram.comp twigBatchProgram

theorem bud_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := budBatchProgram.time.comp twigBound
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂
      (preparedCost budBatchProgram budValid twigRequest)
      (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  apply prepared_rate budBatchProgram twigBound budValid twigRequest G ε he q
  intro r a ha
  obtain ⟨w,S,D,K,Z,rfl⟩ := weave_run G r a ha
  let a := nodeTask w S D r K Z
  let L := (scaleWord a.k Z).1.2.1
  let B := min D n
  let M := min (thresholdWord D Z 1).1 n
  let jobs := (UnitBox.wireSplit a.v).2
  obtain ⟨ok,ds,hm⟩ := bud_actual w S D r K Z
  obtain ⟨ys,eq,len⟩ := bud_supply G w S D r K Z ha
  refine ⟨budArgs w S D r K Z ys,⟨n,w,S,D,r,K,Z,ys,rfl,rfl,eq,ok⟩,?_,len⟩
  have h := repack_run G r a ha
  rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,eq,Function.comp_apply,
    cull_make a (L,B,M,jobs) w S rfl rfl,Function.comp_apply,
    sprout_make a (cullFields a (L,B,M,jobs)) ok w S ds rfl rfl hm]
  exact weave_word a L (sproutList a (cullData a L B M jobs)) h ok.2.2.2.2

#print axioms budCell
#print axioms budCellProgram
#print axioms budRow
#print axioms bud_list
#print axioms budState
#print axioms budPack
#print axioms budPackProgram
#print axioms bud_pack
#print axioms budOp
#print axioms budOpProgram
#print axioms bud_step
#print axioms bud_fold
#print axioms budInput
#print axioms budRun
#print axioms budProgram
#print axioms bud_loop
#print axioms budFeed
#print axioms budFeedProgram
#print axioms bud_feed
#print axioms budLabels
#print axioms budJoin
#print axioms budJoinProgram
#print axioms bud_table
#print axioms bud_join
#print axioms bud_shrink
#print axioms budRestore
#print axioms budRestoreProgram
#print axioms bud_restore
#print axioms budArgs
#print axioms budValid
#print axioms bud_size
#print axioms bud_supply
#print axioms budBatchProgram
#print axioms bud_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
