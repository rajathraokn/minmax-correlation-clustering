import PStem
import CorrelationClustering.AstraDeviceTipRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

noncomputable def tipAbsent (x : Tape) :=
  decide (WordList.Find.run twigKey x = [])

noncomputable def tipAbsentProgram : PolyComputes (fun x => [tipAbsent x]) :=
  (WordList.Find.run_computes twigKeyProgram).comp isEmpty_computes

theorem tip_absent (tags : List (ℕ × Tape)) (x : ℕ) :
    tipAbsent (pairBits (x.bits,twigPairs tags)) = tipFree tags x := by
  have inj : Function.Injective Nat.bits := by
    intro i j h
    simpa only [value_bits] using congrArg value h
  apply Bool.eq_iff_iff.mpr
  rw [tipAbsent,decide_eq_true_eq,twigPairs,WordList.Find.run_encode,
    BinaryOpeningActivity.optionEncode_nil_iff,List.find?_eq_none,tipFree,
    Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,twigKey,
    extractPrefix_pairBits,discardPrefix_pairBits,cull_equal,inj.eq_iff,beq_iff_eq,
    not_exists,not_and,decide_eq_false_iff_not]
  simp only [decide_eq_true_eq]
  simp only [eq_comm]

noncomputable def tipSurvive (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  if flagTest (pairBits (extractPrefix v,i)) then [tipAbsent (pairBits (i,discardPrefix v))]
  else [false]

noncomputable def tipSurviveProgram : PolyComputes tipSurvive := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have h := (((a.comp a).pair b).comp flagTestProgram).cond
    ((b.pair (a.comp b)).comp tipAbsentProgram) (const_computes [false])
  simpa only [tipSurvive,Function.comp_def] using h

noncomputable def tipFilter (x : Tape) :=
  WordList.mapWith tipSurvive (pairBits (x,WordList.Indices.run (extractPrefix x)))

noncomputable def tipFilterProgram : PolyComputes tipFilter := by
  have p := (id_computes.pair (extractPrefix_computes.comp WordList.Indices.run_computes)).comp
    (WordList.mapWith_computes tipSurviveProgram)
  simpa only [tipFilter,Function.comp_def,id_eq] using p

theorem tip_filter (bs : Tape) (tags : List (ℕ × Tape)) :
    tipFilter (pairBits (flagWords bs,twigPairs tags)) = flagWords (tipMask bs tags) := by
  have e : WordList.Indices.run (flagWords bs) = addrWords (List.range bs.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  rw [tipFilter,extractPrefix_pairBits,e,addrWords,WordList.mapWith_encode]
  conv => rhs; unfold flagWords
  simp only [tipMask,List.map_map,Function.comp_def,tipSurvive,extractPrefix_pairBits,
    discardPrefix_pairBits,flag_test,tip_absent]
  apply congrArg WordList.encode
  apply List.map_congr_left
  intro i _
  cases bs[i]?.getD false <;> rfl

def tipOpt (o : Option ℕ) := WordList.Find.optionEncode (o.map Nat.bits)

noncomputable def tipPart (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  if 2 ≤ value (extractPrefix v) then true :: i
  else if tipAbsent (pairBits (i,discardPrefix v)) then [] else true :: i

noncomputable def tipPartProgram : PolyComputes tipPart := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have i := (const_computes [true]).append b
  have e := (b.pair (a.comp b)).comp tipAbsentProgram
  have h := (NatOps.le (const_computes (2 : ℕ).bits) (a.comp a)).cond i
    (e.cond (const_computes []) i)
  simpa only [tipPart,Function.comp_def,value_bits,decide_eq_true_eq,List.cons_append,
    List.nil_append] using h

theorem tip_part (l : ℕ) (tags : List (ℕ × Tape)) (i : ℕ) :
    tipPart (pairBits (pairBits (l.bits,twigPairs tags),i.bits)) = tipOpt (tipKey l tags i) := by
  simp only [tipPart,tipKey,tipOpt,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,tip_absent]
  by_cases h : 1 < l <;> cases e : tipFree tags i <;>
    simp [h,show 2 ≤ l ↔ 1 < l from Iff.rfl,WordList.Find.optionEncode]

noncomputable def tipNeg {p q : Tape → Bool}
    (a : PolyComputes (fun x => [p x])) (b : PolyComputes (fun x => [q x])) :
    PolyComputes (fun x => [if p x then false else !q x]) := by
  have h := a.cond (const_computes [false])
    (b.cond (const_computes [false]) (const_computes [true]))
  convert h using 1
  funext x
  cases p x <;> cases q x <;> rfl

noncomputable def tipAcross (x : Tape) :=
  let v := extractPrefix x
  let c := extractPrefix v
  let i := discardPrefix x
  let us := extractPrefix c
  let t := discardPrefix c
  let row := pairBits (pairBits (WordList.lengthBits us,discardPrefix v),discardPrefix t)
  let d := distAt (pairBits (row,i))
  if flagTest (pairBits (us,i)) then false else !rationalLE (pairBits (d,extractPrefix t))

noncomputable def tipAcrossProgram : PolyComputes (fun x => [tipAcross x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have c := a.comp a
  have us := c.comp a
  have t := c.comp b
  have row := ((us.comp WordList.lengthBits_computes).pair (a.comp b)).pair (t.comp b)
  have d := (row.pair b).comp atProgram
  have r := (d.pair (t.comp a)).comp rationalLEProgram
  have s := (us.pair b).comp flagTestProgram
  simp only [Function.comp_def] at r s
  exact tipNeg s r

def tipRadius (us : Tape) (u : ℕ) (xs : List ℚ) :=
  pairBits (flagWords us,pairBits (BinaryRational.encode (1/(u : ℚ)/4),RationalArray.encode xs))

theorem tip_across (us : Tape) (u : ℕ) (xs : List ℚ) (a b : ℕ) :
    tipAcross (pairBits (pairBits (tipRadius us u xs,a.bits),b.bits)) =
      (!(us[b]?.getD false) && decide (xs[squareIndex us.length b a]?.getD 0 < 1/(u : ℚ)/4)) := by
  have len : WordList.lengthBits (flagWords us) = us.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  simp only [tipAcross,tipRadius,extractPrefix_pairBits,discardPrefix_pairBits,len,flag_test]
  rw [← show oneIndex us.length a xs =
    pairBits (pairBits (us.length.bits,a.bits),RationalArray.encode xs) from rfl,dist_at]
  apply Bool.eq_iff_iff.mpr
  cases us[b]?.getD false <;>
    simp [rationalLE,extractPrefix_pairBits,discardPrefix_pairBits,BinaryRational.decode_encode]

noncomputable def tipHit (x : Tape) :=
  let v := extractPrefix x
  let d := extractPrefix v
  let c := discardPrefix d
  let j := discardPrefix x
  let g := fun i => tipPart (pairBits (extractPrefix d,i))
  let t := pairBits (pairBits (extractPrefix c,j),discardPrefix c)
  if natEq (pairBits (g j,g (discardPrefix v))) then
    !(decide (WordList.Find.run tipAcross t = [])) else false

noncomputable def tipHitProgram : PolyComputes (fun x => [tipHit x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have d := a.comp a
  have c := d.comp b
  have g := d.comp a
  have h := ((g.pair b).comp tipPartProgram).pair ((g.pair (a.comp b)).comp tipPartProgram)
  have t := ((c.comp a).pair b).pair (c.comp b)
  have e := (t.comp (WordList.Find.run_computes tipAcrossProgram)).comp isEmpty_computes
  have p := (h.comp natEq_computes).cond
    (e.cond (const_computes [false]) (const_computes [true])) (const_computes [false])
  have lift (i j : Bool) : [if i then !j else false] =
      (if i then (if j then [false] else [true]) else [false]) := by cases i <;> cases j <;> rfl
  simpa only [tipHit,Function.comp_def,lift] using p

def tipContext (l : ℕ) (tags : List (ℕ × Tape)) (bs us : Tape) (u : ℕ) (xs : List ℚ) :=
  pairBits (pairBits (l.bits,twigPairs tags),pairBits (tipRadius us u xs,addrWords (flagPoints bs)))

theorem tip_hit (l : ℕ) (tags : List (ℕ × Tape)) (bs us : Tape) (u : ℕ) (xs : List ℚ)
    (x a : ℕ) :
    tipHit (pairBits (pairBits (tipContext l tags bs us u xs,x.bits),a.bits)) =
      (decide (tipKey l tags a = tipKey l tags x) && (flagPoints bs).any fun b =>
        !(us[b]?.getD false) && decide (xs[squareIndex us.length b a]?.getD 0 < 1/(u : ℚ)/4)) := by
  simp only [tipHit,tipContext,extractPrefix_pairBits,discardPrefix_pairBits,tip_part,tipOpt,harvest_same]
  split
  · rename_i h
    rw [h,Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',decide_eq_false_iff_not,addrWords,WordList.Find.run_encode,
      BinaryOpeningActivity.optionEncode_nil_iff,List.find?_eq_none,List.any_eq_true]
    simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,tip_across,
      not_forall,not_not,exists_prop]
  · simp_all

noncomputable def tipKeep (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let us := extractPrefix (extractPrefix (discardPrefix v))
  let t := WordList.Find.run tipHit (pairBits (x,selectVertices us))
  if flagTest (pairBits (us,i)) then decide (t = []) else false

noncomputable def tipKeepProgram : PolyComputes (fun x => [tipKeep x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have us := ((a.comp b).comp a).comp a
  have t := (id_computes.pair (us.comp selectProgram)).comp (WordList.Find.run_computes tipHitProgram)
  have p := ((us.pair b).comp flagTestProgram).cond (t.comp isEmpty_computes) (const_computes [false])
  have lift (i j : Bool) : [if i then j else false] =
      (if i then [j] else [false]) := by cases i <;> rfl
  simpa only [tipKeep,Function.comp_def,id_eq,lift] using p

theorem tip_keep (l : ℕ) (tags : List (ℕ × Tape)) (bs us : Tape) (u : ℕ) (xs : List ℚ)
    (x : ℕ) :
    tipKeep (pairBits (tipContext l tags bs us u xs,x.bits)) =
      (us[x]?.getD false && !tipTouch bs us u xs (tipKey l tags) x) := by
  have e : extractPrefix (extractPrefix (discardPrefix (tipContext l tags bs us u xs))) =
      flagWords us := by simp only [tipContext,tipRadius,discardPrefix_pairBits,extractPrefix_pairBits]
  simp only [tipKeep,extractPrefix_pairBits,discardPrefix_pairBits,e,flag_test,select_vertices]
  cases us[x]?.getD false
  · rfl
  rw [if_pos rfl,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,addrWords,WordList.Find.run_encode,
    BinaryOpeningActivity.optionEncode_nil_iff,List.find?_eq_none,Bool.not_eq_true',
    ← Bool.not_eq_true,tipTouch,List.any_eq_true]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,tip_hit,
    not_exists,not_and]

def tipEncode : Option ℕ ⊕ Option ℕ → Tape
  | .inl a => false :: tipOpt a
  | .inr a => true :: tipOpt a

theorem tip_inj : Function.Injective tipEncode := by
  have inj : Function.Injective Nat.bits := by
    intro i j h
    simpa only [value_bits] using congrArg value h
  have e : Function.Injective tipOpt := by
    intro i j
    cases i <;> cases j <;> simp [tipOpt,WordList.Find.optionEncode,inj.eq_iff]
  intro i j
  cases i <;> cases j <;> simp [tipEncode,e.eq_iff]

noncomputable def tipCell (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let t := extractPrefix v
  if tipKeep (pairBits (t,i)) then true :: tipPart (pairBits (extractPrefix t,i))
  else false :: harvestCode (pairBits (discardPrefix v,i))

noncomputable def tipCellProgram : PolyComputes tipCell := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have t := a.comp a
  have g := ((t.comp a).pair b).comp tipPartProgram
  have f := ((a.comp b).pair b).comp harvestCodeProgram
  have p := ((t.pair b).comp tipKeepProgram).cond ((const_computes [true]).append g)
    ((const_computes [false]).append f)
  simpa only [tipCell,Function.comp_def,List.cons_append,List.nil_append] using p

theorem tip_cell (l : ℕ) (tags : List (ℕ × Tape)) (bs us : Tape) (u : ℕ) (xs : List ℚ)
    (q : ℚ) (cs : List ℕ) (x : ℕ) :
    let v := pairBits (tipContext l tags bs us u xs,labelContext bs.length q xs cs)
    tipCell (pairBits (v,x.bits)) = tipEncode (tipAttach bs us u xs
      (fun i => localChoice bs.length i q xs cs) (tipKey l tags) x) := by
  intro v
  have e : extractPrefix (tipContext l tags bs us u xs) = pairBits (l.bits,twigPairs tags) := by
    rw [tipContext,extractPrefix_pairBits]
  simp only [tipCell,v,extractPrefix_pairBits,discardPrefix_pairBits,tip_keep,tipAttach,e,tip_part,
    harvest_code]
  split <;> rfl

noncomputable def tipSame (x : Tape) :=
  let v := extractPrefix x
  cullEqual (pairBits (tipCell (pairBits (extractPrefix v,discardPrefix x)),tipCell v))

noncomputable def tipSameProgram : PolyComputes (fun x => [tipSame x]) := by
  have a := extractPrefix_computes
  have t := ((a.comp a).pair discardPrefix_computes).comp tipCellProgram
  have p := (t.pair (a.comp tipCellProgram)).comp cullEqualProgram
  simpa only [tipSame,Function.comp_def] using p

noncomputable def tipPick (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let h := WordList.Find.run tipSame (pairBits (pairBits (extractPrefix v,i),discardPrefix v))
  if h = [] then true :: i else h

noncomputable def tipPickProgram : PolyComputes tipPick := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have h := (((a.comp a).pair b).pair (a.comp b)).comp (WordList.Find.run_computes tipSameProgram)
  have p := (h.comp isEmpty_computes).cond ((const_computes [true]).append b) h
  simpa only [tipPick,Function.comp_def,decide_eq_true_eq,List.cons_append,List.nil_append] using p

theorem tip_pick (v : Tape) (f : ℕ → Option ℕ ⊕ Option ℕ)
    (h : ∀ i : ℕ, tipCell (pairBits (v,i.bits)) = tipEncode (f i)) (is : List ℕ) (x : ℕ) :
    tipPick (pairBits (pairBits (v,addrWords is),x.bits)) = true :: (rep is f x).bits := by
  simp only [tipPick,extractPrefix_pairBits,discardPrefix_pairBits,addrWords,
    WordList.Find.run_encode,List.find?_map,Function.comp_def,tipSame,h,cull_equal,
    tip_inj.eq_iff,rep]
  cases is.find? (fun i => decide (f i = f x)) <;> rfl

noncomputable def tipVector (x : Tape) :=
  WordList.mapWith tipPick (pairBits (x,discardPrefix x))

noncomputable def tipVectorProgram : PolyComputes tipVector := by
  have p := (id_computes.pair discardPrefix_computes).comp (WordList.mapWith_computes tipPickProgram)
  simpa only [tipVector,Function.comp_def,id_eq] using p

theorem tip_vector (v : Tape) (f : ℕ → Option ℕ ⊕ Option ℕ)
    (h : ∀ i : ℕ, tipCell (pairBits (v,i.bits)) = tipEncode (f i)) (is : List ℕ) :
    tipVector (pairBits (v,addrWords is)) = twigIds (is.map (rep is f)) := by
  rw [tipVector,discardPrefix_pairBits]
  have e := tip_pick v f h is
  unfold addrWords at *
  simp only [WordList.mapWith_encode,twigIds,List.map_map,Function.comp_def,e]

noncomputable def tipPrepare (x : Tape) :=
  let v := budFeed x
  let us := extractPrefix v
  let data := discardPrefix x
  let d := denseLift data
  let m := extractPrefix (flagData d)
  let row := (discardPrefix (extractPrefix (discardPrefix (flagData d)))).tail
  let lab := pairBits (pairBits (WordList.lengthBits m,labelRadius d),pairBits (row,centersRun d))
  let u := (128*value (extractPrefix (discardPrefix data))).bits
  let q := BinaryRational.encode (1/(value u : ℚ)/4)
  let radius := pairBits (us,pairBits (q,row))
  let probe := pairBits (pairBits (tipFilter v,u),discardPrefix (flagData data))
  let c := pairBits (pairBits (limbProbe probe,discardPrefix v),pairBits (radius,selectVertices m))
  pairBits (pairBits (c,lab),WordList.Indices.run m)

noncomputable def tipPrepareProgram : PolyComputes tipPrepare := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have v := budFeedProgram
  have d := b.comp denseLiftProgram
  have t := d.comp flagDataProgram
  have m := t.comp a
  have row := (((t.comp b).comp a).comp b).comp WordOperations.tail_computes
  have lab := ((m.comp WordList.lengthBits_computes).pair (d.comp labelRadiusProgram)).pair
    (row.pair (d.comp centersProgram))
  have u := NatOps.mul (const_computes (128 : ℕ).bits) ((b.comp b).comp a)
  have q := RatOps.div (RatOps.div (RatOps.const 1) (RatOps.nat u)) (RatOps.const 4)
  have rad := (v.comp a).pair (q.pair row)
  have probe := ((v.comp tipFilterProgram).pair u).pair ((b.comp flagDataProgram).comp b)
  have c := ((probe.comp limbProbeProgram).pair (v.comp b)).pair (rad.pair (m.comp selectProgram))
  have p := (c.pair lab).pair (m.comp WordList.Indices.run_computes)
  simp only [Function.comp_def,value_bits] at p
  unfold tipPrepare
  simp only [value_bits]
  exact p

noncomputable def tipRun := tipVector ∘ tipPrepare

noncomputable def tipRunProgram : PolyComputes tipRun := tipPrepareProgram.comp tipVectorProgram

theorem tip_run (read : Query (Fin n)) (S : Finset (Fin n)) (k L B : ℕ) :
    let bs := packedMask S
    let qs := denseRows read
    tipRun (sproutSeed k (lightZ k L) B (denseRequest k L L bs qs)) =
      twigIds (tipLabels k L B qs bs) := by
  intro bs qs
  let xs := stretchRows qs
  let us := localRemain k L L bs xs
  let tags := tipTags k L (lightZ k L) B us xs
  let l := limbCount (128*L) (tipMask us tags) qs
  let q := (localTick k L L bs xs : ℚ)/(128*L : ℕ)
  let cs := orderedIds k L L bs xs
  let d := denseRequest k L L bs qs
  let seed := sproutSeed k (lightZ k L) B d
  let t := flagRequest k L L bs (distReply 0 xs [])
  have ce : centersRun t = addrWords cs := by
    unfold t cs
    rw [centersRun,Function.comp_apply,Function.comp_apply,flags_vertices,vertex_context,
      context_order,orderedIds,centerList]
  have fd : flagData t = pairBits (flagWords bs,distReply 0 xs []) := by
    simp only [t,flagData,flagRequest,discardPrefix_pairBits]
  have ud : extractPrefix (discardPrefix d) = L.bits := by
    simp only [d,denseRequest,flagRequest,extractPrefix_pairBits,discardPrefix_pairBits]
  have row : discardPrefix (flagData d) = UnitBox.wireRow qs := by
    simp only [d,denseRequest,flagRequest,flagData,discardPrefix_pairBits]
  have e : budFeed seed = pairBits (flagWords us,twigPairs tags) :=
    bud_feed read S k L L (lightZ k L) B
  have a : discardPrefix seed = d := by simp only [seed,sproutSeed,discardPrefix_pairBits]
  have f : denseLift d = t := dense_lift _ _ _ _ _
  have r : labelRadius t = BinaryRational.encode q := label_radius _ _ _ _ _
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have ids : WordList.Indices.run (flagWords bs) = addrWords (List.range bs.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  rw [tipRun,Function.comp_apply]
  generalize hs : sproutSeed k (lightZ k L) B (denseRequest k L L bs qs) = v
  have hv : seed = v := hs
  rw [← hv]
  simp only [tipPrepare,e,a,f,ud,row,fd,r,ce,distReply,extractPrefix_pairBits,discardPrefix_pairBits,
    List.tail_cons,tip_filter,limb_probe,len,ids,value_bits,select_vertices]
  exact tip_vector (pairBits (tipContext l tags bs us (128*L) xs,labelContext bs.length q xs cs))
    (tipAttach bs us (128*L) xs (tipChoice k L L bs xs) (tipKey l tags)) (tip_cell l tags bs us (128*L) xs q cs) (List.range bs.length)

noncomputable def tipEntry (x : Tape) :=
  let v := extractPrefix x
  let c := extractPrefix v
  let k := extractPrefix c
  let d := discardPrefix v
  let l := extractPrefix (discardPrefix c)
  let B := discardPrefix (discardPrefix c)
  let t := WordList.lengthBits l
  let K := WordList.lengthBits k
  let w := discardPrefix (flagData d)
  let f := pairBits (K,pairBits (t,pairBits (l,pairBits (discardPrefix x,w))))
  let q := (524288*value K*value t).bits
  tipRun (pairBits (pairBits (k,pairBits (q,B)),f))

noncomputable def tipEntryProgram : PolyComputes tipEntry := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have c := a.comp a
  have k := c.comp a
  have v := c.comp b
  have l := v.comp a
  have t := l.comp WordList.lengthBits_computes
  have K := k.comp WordList.lengthBits_computes
  have w := ((a.comp b).comp flagDataProgram).comp b
  have f := K.pair (t.pair (l.pair (b.pair w)))
  have q := NatOps.mul (NatOps.mul (const_computes (524288 : ℕ).bits) K) t
  have p := ((k.pair (q.pair (v.comp b))).pair f).comp tipRunProgram
  simpa only [tipEntry,Function.comp_def,value_bits] using p

theorem tip_entry (read : Query (Fin n)) (S : Finset (Fin n)) (a : NodeTask) (L B : ℕ)
    (h : a.qs = denseRows read) :
    tipEntry (pairBits (sproutContext a L B,flagWords (packedMask S))) =
      twigIds (tipLabels a.k L B a.qs (packedMask S)) := by
  have e (i : ℕ) : WordList.lengthBits (trialList i) = i.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  simp only [tipEntry,sproutContext,sheetDense,denseRequest,flagData,flagRequest,
    extractPrefix_pairBits,discardPrefix_pairBits,e,value_bits,h]
  change tipRun (sproutSeed a.k (lightZ a.k L) B
    (denseRequest a.k L L (packedMask S) (denseRows read))) = _
  rw [tip_run]

noncomputable def tipFill (x : Tape) :=
  let v := extractPrefix x
  let c := extractPrefix v
  let l := WordList.lengthBits (extractPrefix (discardPrefix c))
  let p := pairBits (extractPrefix c,pairBits (l,discardPrefix x))
  let ms := cullFeed (pairBits (p,discardPrefix v))
  WordList.mapWith tipEntry (pairBits (v,ms))

noncomputable def tipFillProgram : PolyComputes tipFill := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have c := a.comp a
  have l := ((c.comp b).comp a).comp WordList.lengthBits_computes
  have p := (c.comp a).pair (l.pair b)
  have ms := (p.pair (a.comp b)).comp cullFeedProgram
  have h := (a.pair ms).comp (WordList.mapWith_computes tipEntryProgram)
  simpa only [tipFill,Function.comp_def] using h

theorem tip_fill (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask read S B r K Z
    let L := (scaleWord a.k Z).1.2.1
    let M := min (thresholdWord B Z 1).1 n
    tipFill (pairBits (sproutContext a L (min B n),M.bits)) =
      budLabels (budRows read S B r K Z) := by
  intro a L M
  let ms := cullMasks a.k K Z L M a.bs (stretchRows a.qs)
  have d : sheetDense a = denseRequest a.k K Z (packedMask S) (denseRows read) := rfl
  have e : WordList.lengthBits (trialList L) = L.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have z : cullFeed (sproutSeed a.k L M (sheetDense a)) = harvestList ms := by
    rw [d,cull_feed]
    rfl
  unfold sproutSeed at z
  have t := tip_rows read S B r K Z
  rw [budLabels,← t]
  simp only [tipFill,sproutContext,extractPrefix_pairBits,discardPrefix_pairBits,e,z,
    harvestList,WordList.mapWith_encode,List.map_map,Function.comp_def]
  apply congrArg WordList.encode
  apply List.map_congr_left
  intro bs h
  have hm : bs ∈ ms := h
  change bs ∈ cullMasks a.k K Z L M (packedMask S) (stretchRows (denseRows read)) at hm
  rw [cull_grid read S a.k K Z L (thresholdWord B Z 1).1] at hm
  obtain ⟨P,_,rfl⟩ := List.mem_map.mp hm
  exact tip_entry read P a L (min B n) rfl

def tipRequest (a : NodeTask) (i : LimbArgs) :=
  pairBits (stemDense a,pairBits (i.2.1.bits,UnitBox.wireRow i.2.2.2.2.2))

theorem tip_length (a : NodeTask) (i : LimbArgs) :
    (tipRequest a i).length ≤ (stemRequest a i).length := by
  simp only [tipRequest,stemRequest,pairBits_length]
  omega

noncomputable def tipRestore (x : Tape) :=
  let t := tipFill (discardPrefix (stemRestore x))
  pairBits (extractPrefix x,pairBits (extractPrefix (discardPrefix x),
    pairBits (t,discardPrefix (discardPrefix x))))

noncomputable def tipRestoreProgram : PolyComputes tipRestore := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have t := (stemRestoreProgram.comp b).comp tipFillProgram
  have p := a.pair ((b.comp a).pair (t.pair (b.comp b)))
  simpa only [tipRestore,Function.comp_def] using p

theorem tip_suffix (d b x y : Tape) :
    discardPrefix (stemRestore (pairBits (d,pairBits (b,x)))) =
      discardPrefix (stemRestore (pairBits (d,pairBits (b,y)))) := by
  simp only [stemRestore,stemSetup,extractPrefix_pairBits,discardPrefix_pairBits]

theorem tip_restore (a : NodeTask) (i : LimbArgs) (ok : budValid a i) :
    tipRestore (tipRequest a i) = stemRequest a i := by
  have e : discardPrefix (stemRestore (tipRequest a i)) =
      discardPrefix (twigRequest a i) := by
    rw [← stem_restore _ _ ok]
    exact tip_suffix _ _ _ _
  rw [tipRestore,e]
  obtain ⟨m,w,S,B,r,K,Z,ys,rfl,rfl,_⟩ := ok
  have h := tip_fill w S B r K Z
  simp only [twigRequest,tipRequest,stemRequest,budArgs,extractPrefix_pairBits,discardPrefix_pairBits]
  exact congrArg (fun z => pairBits (stemDense (nodeTask w S B r K Z),
    pairBits ((min B m).bits,pairBits (z,UnitBox.wireRow ys)))) h

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def tipBatchProgram :
    PolyComputes (((((((((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) ∘ sproutMake) ∘ cullMake) ∘ limbJoin) ∘ twigExpand) ∘ budRestore) ∘ stemRestore) ∘ tipRestore) :=
  tipRestoreProgram.comp stemBatchProgram

theorem tip_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := tipBatchProgram.time.comp twigBound
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂
      (preparedCost tipBatchProgram budValid tipRequest)
      (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  apply prepared_rate tipBatchProgram twigBound budValid tipRequest G ε he q
  intro r a ha
  obtain ⟨w,S,D,K,Z,rfl⟩ := weave_run G r a ha
  let a := nodeTask w S D r K Z
  let L := (scaleWord a.k Z).1.2.1
  let B := min D n
  let M := min (thresholdWord D Z 1).1 n
  let jobs := (UnitBox.wireSplit a.v).2
  obtain ⟨ok,ds,hm⟩ := bud_actual w S D r K Z
  obtain ⟨ys,eq,len⟩ := bud_supply G w S D r K Z ha
  have valid : budValid a (budArgs w S D r K Z ys) := ⟨n,w,S,D,r,K,Z,ys,rfl,rfl,eq,ok⟩
  refine ⟨_,valid,?_,(tip_length _ _).trans ((stem_length _ _).trans len)⟩
  have h := repack_run G r a ha
  rw [Function.comp_apply,tip_restore _ _ valid,Function.comp_apply,stem_restore _ _ valid,Function.comp_apply,Function.comp_apply,Function.comp_apply,eq,Function.comp_apply,
    cull_make a (L,B,M,jobs) w S rfl rfl,Function.comp_apply,
    sprout_make a (cullFields a (L,B,M,jobs)) ok w S ds rfl rfl hm]
  exact weave_word a L (sproutList a (cullData a L B M jobs)) h ok.2.2.2.2



#print axioms tipAbsent
#print axioms tipAbsentProgram
#print axioms tip_absent
#print axioms tipSurvive
#print axioms tipSurviveProgram
#print axioms tipFilter
#print axioms tipFilterProgram
#print axioms tip_filter
#print axioms tipOpt
#print axioms tipPart
#print axioms tipPartProgram
#print axioms tip_part
#print axioms tipNeg
#print axioms tipAcross
#print axioms tipAcrossProgram
#print axioms tipRadius
#print axioms tip_across
#print axioms tipHit
#print axioms tipHitProgram
#print axioms tipContext
#print axioms tip_hit
#print axioms tipKeep
#print axioms tipKeepProgram
#print axioms tip_keep
#print axioms tipEncode
#print axioms tip_inj
#print axioms tipCell
#print axioms tipCellProgram
#print axioms tip_cell
#print axioms tipSame
#print axioms tipSameProgram
#print axioms tipPick
#print axioms tipPickProgram
#print axioms tip_pick
#print axioms tipVector
#print axioms tipVectorProgram
#print axioms tip_vector
#print axioms tipPrepare
#print axioms tipPrepareProgram
#print axioms tipRun
#print axioms tipRunProgram
#print axioms tip_run
#print axioms tipEntry
#print axioms tipEntryProgram
#print axioms tip_entry
#print axioms tipFill
#print axioms tipFillProgram
#print axioms tip_fill
#print axioms tipRequest
#print axioms tip_length
#print axioms tipRestore
#print axioms tipRestoreProgram
#print axioms tip_suffix
#print axioms tip_restore
#print axioms tipBatchProgram
#print axioms tip_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
