import PRind
import CorrelationClustering.AstraDeviceKnotRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576

def knotPack (key : Tape × Option ℕ) := pairBits (flagWords key.1,tipOpt key.2)

theorem knot_inj : Function.Injective knotPack := by
  have inv (t : Tape) : flattenWords (flagWords t) = t := by
    rw [flagWords,flatten_words]
    induction t <;> simp [*]
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have e := congrArg (fun t => flattenWords (extractPrefix t)) h
  have f := congrArg discardPrefix h
  simp only [knotPack,extractPrefix_pairBits,discardPrefix_pairBits,inv] at e f
  have g : (Sum.inl a : Option ℕ ⊕ Option ℕ) = .inl b :=
    tip_inj (congrArg (List.cons false) f)
  exact Prod.ext e (Sum.inl.inj g)

def knotData (tags : List (ℕ × Tape)) (rows : TwigData) (v : List ℕ) :=
  pairBits (pairBits (twigPairs tags,twigTable rows),twigIds v)

noncomputable def knotSig (x : Tape) :=
  let d := extractPrefix x
  let i := discardPrefix x
  let v := extractPrefix d
  let t := pairBits (pairBits (i,discardPrefix v),extractPrefix v)
  let hits := WordList.mapWith (fun z => [twigTest z]) t
  let blank := WordList.Find.run twigTest t = []
  pairBits (hits,if blank then WordList.Lookup.run (pairBits (i,discardPrefix d)) else [])

noncomputable def knotSigProgram : PolyComputes knotSig := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have v := a.comp a
  have t := (b.pair (v.comp b)).pair (v.comp a)
  have hits := t.comp (WordList.mapWith_computes twigTestProgram)
  have blank := (t.comp (WordList.Find.run_computes twigTestProgram)).comp isEmpty_computes
  have y := (b.pair (a.comp b)).comp WordList.Lookup.run_computes
  have p := hits.pair (blank.cond y (const_computes []))
  simpa only [knotSig,Function.comp_def,decide_eq_true_eq] using p

theorem knot_sig (tags : List (ℕ × Tape)) (rows : TwigData) (v : List ℕ) (x : ℕ) :
    knotSig (pairBits (knotData tags rows v,x.bits)) = knotPack (knotKey tags rows v x) := by
  have l : WordList.Lookup.run (pairBits (x.bits,twigIds v)) = tipOpt v[x]? := by
    rw [twigIds,WordList.Lookup.run_encode,List.getElem?_map]
    cases v[x]? <;> rfl
  have m : WordList.mapWith (fun z => [twigTest z])
      (pairBits (pairBits (x.bits,twigTable rows),twigPairs tags)) =
      flagWords (knotHits tags rows x) := by
    simp only [twigPairs,WordList.mapWith_encode,List.map_map,Function.comp_def,twig_test]
    simp only [flagWords,knotHits,List.map_map,Function.comp_def]
  simp only [knotSig,knotData,extractPrefix_pairBits,discardPrefix_pairBits,l,m,twig_miss,knotPack,knotKey]
  cases tags.any (twigHit rows x) <;> rfl

noncomputable def knotEqual (x : Tape) :=
  let v := extractPrefix x
  cullEqual (pairBits (knotSig (pairBits (extractPrefix v,discardPrefix x)),knotSig v))

noncomputable def knotEqualProgram : PolyComputes (fun x => [knotEqual x]) := by
  have a := extractPrefix_computes
  have t := ((a.comp a).pair discardPrefix_computes).comp knotSigProgram
  have p := (t.pair (a.comp knotSigProgram)).comp cullEqualProgram
  simpa only [knotEqual,Function.comp_def] using p

noncomputable def knotPart (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let h := WordList.Find.run knotEqual (pairBits (pairBits (extractPrefix v,i),discardPrefix v))
  if h = [] then true :: i else h

noncomputable def knotPartProgram : PolyComputes knotPart := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have h := (((a.comp a).pair b).pair (a.comp b)).comp (WordList.Find.run_computes knotEqualProgram)
  have p := (h.comp isEmpty_computes).cond ((const_computes [true]).append b) h
  simpa only [knotPart,Function.comp_def,decide_eq_true_eq,List.cons_append,List.nil_append] using p

def knotPartData (n : ℕ) (tags : List (ℕ × Tape)) (rows : TwigData) (v : List ℕ) :=
  pairBits (knotData tags rows v,addrWords (List.range n))

theorem knot_part (m : ℕ) (tags : List (ℕ × Tape)) (rows : TwigData) (v : List ℕ) (x : ℕ) :
    knotPart (pairBits (knotPartData m tags rows v,x.bits)) = tipOpt (knotIndex m tags rows v x) := by
  simp only [knotPart,knotPartData,extractPrefix_pairBits,discardPrefix_pairBits,addrWords,
    WordList.Find.run_encode,List.find?_map,Function.comp_def,knotEqual,knot_sig,cull_equal,
    knot_inj.eq_iff,knotIndex,rep]
  cases (List.range m).find? (fun i => decide (knotKey tags rows v i = knotKey tags rows v x)) <;> rfl

noncomputable def knotProbe (x : Tape) :=
  let v := extractPrefix x
  let d := extractPrefix v
  let c := discardPrefix d
  let j := discardPrefix x
  let g := fun i => knotPart (pairBits (extractPrefix d,i))
  let t := pairBits (pairBits (extractPrefix c,j),discardPrefix c)
  if natEq (pairBits (g j,g (discardPrefix v))) then
    !(decide (WordList.Find.run tipAcross t = [])) else false

noncomputable def knotProbeProgram : PolyComputes (fun x => [knotProbe x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have d := a.comp a
  have c := d.comp b
  have g := d.comp a
  have h := ((g.pair b).comp knotPartProgram).pair ((g.pair (a.comp b)).comp knotPartProgram)
  have t := ((c.comp a).pair b).pair (c.comp b)
  have e := (t.comp (WordList.Find.run_computes tipAcrossProgram)).comp isEmpty_computes
  have p := (h.comp natEq_computes).cond
    (e.cond (const_computes [false]) (const_computes [true])) (const_computes [false])
  have lift (i j : Bool) : [if i then !j else false] =
      (if i then (if j then [false] else [true]) else [false]) := by cases i <;> cases j <;> rfl
  simpa only [knotProbe,Function.comp_def,lift] using p

def knotContext (m : ℕ) (tags : List (ℕ × Tape)) (rows : TwigData) (ys : List ℕ) (bs us : Tape) (u : ℕ) (xs : List ℚ) :=
  pairBits (knotPartData m tags rows ys,pairBits (tipRadius us u xs,addrWords (flagPoints bs)))

theorem knot_probe (m : ℕ) (tags : List (ℕ × Tape)) (rows : TwigData) (ys : List ℕ) (bs us : Tape) (u : ℕ) (xs : List ℚ)
    (x a : ℕ) :
    knotProbe (pairBits (pairBits (knotContext m tags rows ys bs us u xs,x.bits),a.bits)) =
      (decide (knotIndex m tags rows ys a = knotIndex m tags rows ys x) && (flagPoints bs).any fun b =>
        !(us[b]?.getD false) && decide (xs[squareIndex us.length b a]?.getD 0 < 1/(u : ℚ)/4)) := by
  simp only [knotProbe,knotContext,extractPrefix_pairBits,discardPrefix_pairBits,knot_part,tipOpt,harvest_same]
  split
  · rename_i h
    rw [h,Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',decide_eq_false_iff_not,addrWords,WordList.Find.run_encode,
      BinaryOpeningActivity.optionEncode_nil_iff,List.find?_eq_none,List.any_eq_true]
    simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,tip_across,
      not_forall,not_not,exists_prop]
  · simp_all

noncomputable def knotKeep (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let us := extractPrefix (extractPrefix (discardPrefix v))
  let t := WordList.Find.run knotProbe (pairBits (x,selectVertices us))
  if flagTest (pairBits (us,i)) then decide (t = []) else false

noncomputable def knotKeepProgram : PolyComputes (fun x => [knotKeep x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have us := ((a.comp b).comp a).comp a
  have t := (id_computes.pair (us.comp selectProgram)).comp (WordList.Find.run_computes knotProbeProgram)
  have p := ((us.pair b).comp flagTestProgram).cond (t.comp isEmpty_computes) (const_computes [false])
  have lift (i j : Bool) : [if i then j else false] =
      (if i then [j] else [false]) := by cases i <;> rfl
  simpa only [knotKeep,Function.comp_def,id_eq,lift] using p

theorem knot_keep (m : ℕ) (tags : List (ℕ × Tape)) (rows : TwigData) (ys : List ℕ) (bs us : Tape) (u : ℕ) (xs : List ℚ)
    (x : ℕ) :
    knotKeep (pairBits (knotContext m tags rows ys bs us u xs,x.bits)) =
      (us[x]?.getD false && !tipTouch bs us u xs (knotIndex m tags rows ys) x) := by
  have e : extractPrefix (extractPrefix (discardPrefix (knotContext m tags rows ys bs us u xs))) =
      flagWords us := by simp only [knotContext,tipRadius,discardPrefix_pairBits,extractPrefix_pairBits]
  simp only [knotKeep,extractPrefix_pairBits,discardPrefix_pairBits,e,flag_test,select_vertices]
  cases us[x]?.getD false
  · rfl
  rw [if_pos rfl,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,addrWords,WordList.Find.run_encode,
    BinaryOpeningActivity.optionEncode_nil_iff,List.find?_eq_none,Bool.not_eq_true',
    ← Bool.not_eq_true,tipTouch,List.any_eq_true]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,knot_probe,
    not_exists,not_and]

noncomputable def knotCell (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let t := extractPrefix v
  if knotKeep (pairBits (t,i)) then true :: knotPart (pairBits (extractPrefix t,i))
  else false :: harvestCode (pairBits (discardPrefix v,i))

noncomputable def knotCellProgram : PolyComputes knotCell := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have t := a.comp a
  have g := ((t.comp a).pair b).comp knotPartProgram
  have f := ((a.comp b).pair b).comp harvestCodeProgram
  have p := ((t.pair b).comp knotKeepProgram).cond ((const_computes [true]).append g)
    ((const_computes [false]).append f)
  simpa only [knotCell,Function.comp_def,List.cons_append,List.nil_append] using p

theorem knot_cell (m : ℕ) (tags : List (ℕ × Tape)) (rows : TwigData) (ys : List ℕ) (bs us : Tape) (u : ℕ) (xs : List ℚ)
    (q : ℚ) (cs : List ℕ) (x : ℕ) :
    let v := pairBits (knotContext m tags rows ys bs us u xs,labelContext bs.length q xs cs)
    knotCell (pairBits (v,x.bits)) = tipEncode (tipAttach bs us u xs
      (fun i => localChoice bs.length i q xs cs) (knotIndex m tags rows ys) x) := by
  intro v
  have e : extractPrefix (knotContext m tags rows ys bs us u xs) = knotPartData m tags rows ys := by
    rw [knotContext,extractPrefix_pairBits]
  simp only [knotCell,v,extractPrefix_pairBits,discardPrefix_pairBits,knot_keep,tipAttach,e,knot_part,
    harvest_code]
  split <;> rfl

noncomputable def knotSame (x : Tape) :=
  let v := extractPrefix x
  cullEqual (pairBits (knotCell (pairBits (extractPrefix v,discardPrefix x)),knotCell v))

noncomputable def knotSameProgram : PolyComputes (fun x => [knotSame x]) := by
  have a := extractPrefix_computes
  have t := ((a.comp a).pair discardPrefix_computes).comp knotCellProgram
  have p := (t.pair (a.comp knotCellProgram)).comp cullEqualProgram
  simpa only [knotSame,Function.comp_def] using p

noncomputable def knotPick (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let h := WordList.Find.run knotSame (pairBits (pairBits (extractPrefix v,i),discardPrefix v))
  if h = [] then true :: i else h

noncomputable def knotPickProgram : PolyComputes knotPick := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have h := (((a.comp a).pair b).pair (a.comp b)).comp (WordList.Find.run_computes knotSameProgram)
  have p := (h.comp isEmpty_computes).cond ((const_computes [true]).append b) h
  simpa only [knotPick,Function.comp_def,decide_eq_true_eq,List.cons_append,List.nil_append] using p

theorem knot_pick (v : Tape) (f : ℕ → Option ℕ ⊕ Option ℕ)
    (h : ∀ i : ℕ, knotCell (pairBits (v,i.bits)) = tipEncode (f i)) (is : List ℕ) (x : ℕ) :
    knotPick (pairBits (pairBits (v,addrWords is),x.bits)) = true :: (rep is f x).bits := by
  simp only [knotPick,extractPrefix_pairBits,discardPrefix_pairBits,addrWords,
    WordList.Find.run_encode,List.find?_map,Function.comp_def,knotSame,h,cull_equal,
    tip_inj.eq_iff,rep]
  cases is.find? (fun i => decide (f i = f x)) <;> rfl

noncomputable def knotVector (x : Tape) :=
  WordList.mapWith knotPick (pairBits (x,discardPrefix x))

noncomputable def knotVectorProgram : PolyComputes knotVector := by
  have p := (id_computes.pair discardPrefix_computes).comp (WordList.mapWith_computes knotPickProgram)
  simpa only [knotVector,Function.comp_def,id_eq] using p

theorem knot_vector (v : Tape) (f : ℕ → Option ℕ ⊕ Option ℕ)
    (h : ∀ i : ℕ, knotCell (pairBits (v,i.bits)) = tipEncode (f i)) (is : List ℕ) :
    knotVector (pairBits (v,addrWords is)) = twigIds (is.map (rep is f)) := by
  rw [knotVector,discardPrefix_pairBits]
  have e := knot_pick v f h is
  unfold addrWords at *
  simp only [WordList.mapWith_encode,twigIds,List.map_map,Function.comp_def,e]

noncomputable def knotPrepare (x : Tape) :=
  let seed := extractPrefix x
  let r := discardPrefix x
  let v := budFeed seed
  let us := extractPrefix v
  let data := discardPrefix seed
  let d := denseLift data
  let m := extractPrefix (flagData d)
  let row := (discardPrefix (extractPrefix (discardPrefix (flagData d)))).tail
  let lab := pairBits (pairBits (WordList.lengthBits m,labelRadius d),pairBits (row,centersRun d))
  let u := (128*value (WordList.lengthBits (extractPrefix (discardPrefix (discardPrefix data))))).bits
  let q := BinaryRational.encode (1/(value u : ℚ)/4)
  let radius := pairBits (us,pairBits (q,row))
  let rows := WordList.Zip.run (pairBits (cullFeed seed,extractPrefix r))
  let key := pairBits (pairBits (pairBits (discardPrefix v,rows),discardPrefix r),WordList.Indices.run m)
  let c := pairBits (key,pairBits (radius,selectVertices m))
  pairBits (pairBits (c,lab),WordList.Indices.run m)

noncomputable def knotPrepareProgram : PolyComputes knotPrepare := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have v := a.comp budFeedProgram
  have d := (a.comp b).comp denseLiftProgram
  have t := d.comp flagDataProgram
  have m := t.comp a
  have row := (((t.comp b).comp a).comp b).comp WordOperations.tail_computes
  have lab := ((m.comp WordList.lengthBits_computes).pair (d.comp labelRadiusProgram)).pair
    (row.pair (d.comp centersProgram))
  have u := NatOps.mul (const_computes (128 : ℕ).bits) (((((a.comp b).comp b).comp b).comp a).comp WordList.lengthBits_computes)
  have q := RatOps.div (RatOps.div (RatOps.const 1) (RatOps.nat u)) (RatOps.const 4)
  have rad := (v.comp a).pair (q.pair row)
  have rows := ((a.comp cullFeedProgram).pair (b.comp a)).comp WordList.Zip.run_computes
  have key := (((v.comp b).pair rows).pair (b.comp b)).pair (m.comp WordList.Indices.run_computes)
  have c := key.pair (rad.pair (m.comp selectProgram))
  have p := (c.pair lab).pair (m.comp WordList.Indices.run_computes)
  simp only [Function.comp_def,value_bits] at p
  unfold knotPrepare
  simp only [value_bits]
  exact p

noncomputable def knotRun := knotVector ∘ knotPrepare

noncomputable def knotRunProgram : PolyComputes knotRun := knotPrepareProgram.comp knotVectorProgram

def knotInput (seed : Tape) (ys : List (List ℕ)) (v : List ℕ) :=
  pairBits (seed,pairBits (crownWords ys,twigIds v))

theorem knot_eval (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ)
    (ys : List (List ℕ)) (v : List ℕ) :
    let bs := packedMask S
    let qs := denseRows read
    let seed := sproutSeed k L M (denseRequest k K Z bs qs)
    knotRun (knotInput seed ys v) = twigIds (knotMerge k K Z L M bs qs ys v) := by
  intro bs qs seed
  let xs := stretchRows qs
  let us := localRemain k K Z bs xs
  let tags := tipTags k Z L M us xs
  let masks := cullMasks k K Z L M bs xs
  let rows := masks.zip ys
  let q := (localTick k K Z bs xs : ℚ)/(128*Z : ℕ)
  let cs := orderedIds k K Z bs xs
  let d := denseRequest k K Z bs qs
  let t := flagRequest k K Z bs (distReply 0 xs [])
  have ce : centersRun t = addrWords cs := by
    unfold t cs
    rw [centersRun,Function.comp_apply,Function.comp_apply,flags_vertices,vertex_context,
      context_order,orderedIds,centerList]
  have fd : flagData t = pairBits (flagWords bs,distReply 0 xs []) := by
    simp only [t,flagData,flagRequest,discardPrefix_pairBits]
  have ud : WordList.lengthBits (extractPrefix (discardPrefix (discardPrefix d))) = Z.bits := by
    simp only [d,denseRequest,flagRequest,extractPrefix_pairBits,discardPrefix_pairBits,trialList,
      WordList.lengthBits_encode,List.length_replicate]
  have row : discardPrefix (flagData d) = UnitBox.wireRow qs := by
    simp only [d,denseRequest,flagRequest,flagData,discardPrefix_pairBits]
  have e : budFeed seed = pairBits (flagWords us,twigPairs tags) :=
    bud_feed read S k K Z L M
  have a : discardPrefix seed = d := by simp only [seed,sproutSeed,discardPrefix_pairBits,d]
  have f : denseLift d = t := dense_lift _ _ _ _ _
  have r : labelRadius t = BinaryRational.encode q := label_radius _ _ _ _ _
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have ids : WordList.Indices.run (flagWords bs) = addrWords (List.range bs.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  have cull : cullFeed seed = harvestList masks := cull_feed read S k K Z L M
  have zip : WordList.Zip.run (pairBits (harvestList masks,crownWords ys)) = twigTable rows := by
    rw [harvestList,crownWords,WordList.Zip.run_encode,List.zip_map]
    simp only [twigTable,rows,List.map_map,Function.comp_def,Prod.map]
  simp only [knotRun,Function.comp_apply,knotInput,knotPrepare,extractPrefix_pairBits,
    discardPrefix_pairBits,e,a,f,ud,row,fd,r,ce,distReply,List.tail_cons,len,ids,
    value_bits,select_vertices,cull,zip]
  exact knot_vector
    (pairBits (knotContext bs.length tags rows v bs us (128*Z) xs,labelContext bs.length q xs cs))
    (tipAttach bs us (128*Z) xs (tipChoice k K Z bs xs) (knotIndex bs.length tags rows v))
    (knot_cell bs.length tags rows v bs us (128*Z) xs q cs) (List.range bs.length)

noncomputable def knotExit (x : Tape) :=
  knotRun (pairBits (crownSeed (extractPrefix x),discardPrefix x))

noncomputable def knotExitProgram : PolyComputes knotExit := by
  have p := ((extractPrefix_computes.comp crownSeedProgram).pair discardPrefix_computes).comp knotRunProgram
  simpa only [knotExit,Function.comp_def] using p

theorem knot_exit (r i : ℕ) (f : BarkFrame n) (ctx : RindFrame r i f)
    (ys : List (List ℕ)) (v : List ℕ) :
    knotExit (knotInput (rindBegin r f) ys v) = twigIds (knotReturn f ys v) := by
  have h := crown_seed f.w f.S f.B r f.s f.K f.Z (rind_wide r i f ctx)
  have hk := ctx.2.1
  unfold knotExit
  rw [knotInput,extractPrefix_pairBits,discardPrefix_pairBits,rindBegin,h]
  have e := knot_eval f.w f.S (rounds n) f.K f.Z (scaleWord (rounds n) f.Z).1.2.1 (min f.M n) ys v
  unfold knotReturn BarkFrame.p
  rw [hk]
  exact e

def knotReply (f : BarkFrame n) :=
  if 1 < (f.h f.answers).2.card then barkVec (f.heavy f.answers).1 else []

theorem knot_length (r : ℕ) (f : BarkFrame n) :
    (knotInput (rindBegin r f) f.answers (knotReply f)).length =
      2*rindInput r f + 2*rindWords f.answers + rindIds (knotReply f) + 2 := by
  simp only [knotInput,pairBits_length,rind_begin,rind_words_size,rind_ids]
  omega

theorem knot_machine_return (r i : ℕ) (f : BarkFrame n) (ctx : RindFrame r i f) :
    let x := knotInput (rindBegin r f) f.answers (knotReply f)
    let t := 2*rindInput r f + 2*rindWords f.answers + rindIds (knotReply f) + 2
    Nonempty (Turing.TM2OutputsInTime knotExitProgram.program.machine
      x (some (twigIds (barkVec f.result.1))) (knotExitProgram.time.eval t)) := by
  intro x t
  have e : knotExit x = twigIds (barkVec f.result.1) :=
    (knot_exit r i f ctx f.answers (knotReply f)).trans (congrArg twigIds (knot_return f))
  have len : x.length = t := knot_length r f
  rw [← len,← e]
  exact ⟨knotExitProgram.outputs x⟩

#print axioms knotPack
#print axioms knot_inj
#print axioms knotData
#print axioms knotSig
#print axioms knotSigProgram
#print axioms knot_sig
#print axioms knotEqual
#print axioms knotEqualProgram
#print axioms knotPart
#print axioms knotPartProgram
#print axioms knotPartData
#print axioms knot_part
#print axioms knotProbe
#print axioms knotProbeProgram
#print axioms knotContext
#print axioms knot_probe
#print axioms knotKeep
#print axioms knotKeepProgram
#print axioms knot_keep
#print axioms knotCell
#print axioms knotCellProgram
#print axioms knot_cell
#print axioms knotSame
#print axioms knotSameProgram
#print axioms knotPick
#print axioms knotPickProgram
#print axioms knot_pick
#print axioms knotVector
#print axioms knotVectorProgram
#print axioms knot_vector
#print axioms knotPrepare
#print axioms knotPrepareProgram
#print axioms knotRun
#print axioms knotRunProgram
#print axioms knotInput
#print axioms knot_eval
#print axioms knotExit
#print axioms knotExitProgram
#print axioms knot_exit
#print axioms knotReply
#print axioms knot_length
#print axioms knot_machine_return
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
