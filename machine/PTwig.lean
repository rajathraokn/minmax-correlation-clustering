import PLimb
import CorrelationClustering.AstraDeviceTwigNode

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

def twigIds (ys : List ℕ) := WordList.encode (ys.map fun i => true :: i.bits)

def twigTable (rs : TwigData) :=
  WordList.encode (rs.map fun r => pairBits (flagWords r.1,twigIds r.2))

def twigPairs (tags : List (ℕ × Tape)) :=
  WordList.encode (tags.map fun t => pairBits (t.1.bits,flagWords t.2))

noncomputable def twigKey (x : Tape) :=
  cullEqual (pairBits (extractPrefix x,extractPrefix (discardPrefix x)))

noncomputable def twigKeyProgram : PolyComputes (fun x => [twigKey x]) :=
  (extractPrefix_computes.pair (discardPrefix_computes.comp extractPrefix_computes)).comp cullEqualProgram

noncomputable def twigFetch (x : Tape) :=
  discardPrefix (WordList.Find.run twigKey x).tail

noncomputable def twigFetchProgram : PolyComputes twigFetch :=
  ((WordList.Find.run_computes twigKeyProgram).comp WordOperations.tail_computes).comp discardPrefix_computes

theorem twig_fetch (bs : Tape) (rs : TwigData) :
    twigFetch (pairBits (flagWords bs,twigTable rs)) = twigIds (twigRead bs rs) := by
  have inv (t : Tape) : flattenWords (flagWords t) = t := by
    rw [flagWords,flatten_words]
    induction t <;> simp [*]
  have inj : Function.Injective flagWords := Function.LeftInverse.injective inv
  simp only [twigFetch,twigTable,WordList.Find.run_encode]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨t,ys⟩ := r
    rw [twigRead,List.map_cons,List.find?_cons]
    simp only [twigKey,extractPrefix_pairBits,discardPrefix_pairBits,cull_equal,inj.eq_iff,
      decide_eq_true_eq]
    by_cases h : bs = t
    · simp [h,WordList.Find.optionEncode,discardPrefix_pairBits]
    · simp only [decide_eq_false h,if_neg h]
      simpa only [twigKey,extractPrefix_pairBits,discardPrefix_pairBits,cull_equal] using ih

theorem twig_compare (ys : List ℕ) (i j : ℕ) :
    cullEqual (pairBits (WordList.Lookup.run (pairBits (i.bits,twigIds ys)),
      WordList.Lookup.run (pairBits (j.bits,twigIds ys)))) = decide (ys[i]? = ys[j]?) := by
  simp only [twigIds,WordList.Lookup.run_encode,List.getElem?_map,cull_equal]
  apply decide_eq_decide.mpr
  have inj : Function.Injective Nat.bits := by
    intro x y h
    simpa only [value_bits] using congrArg value h
  cases ys[i]? <;> cases ys[j]? <;> simp [inj.eq_iff]

noncomputable def twigTest (x : Tape) :=
  let v := extractPrefix x
  let d := discardPrefix x
  let bs := discardPrefix d
  let ys := twigFetch (pairBits (bs,discardPrefix v))
  let label := fun i => WordList.Lookup.run (pairBits (i,ys))
  if flagTest (pairBits (bs,extractPrefix v)) then
    cullEqual (pairBits (label (extractPrefix d),label (extractPrefix v)))
  else false

noncomputable def twigTestProgram : PolyComputes (fun x => [twigTest x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have bs := b.comp b
  have i := a.comp a
  have y := (bs.pair (a.comp b)).comp twigFetchProgram
  have l := ((b.comp a).pair y).comp WordList.Lookup.run_computes
  have r := (i.pair y).comp WordList.Lookup.run_computes
  have h := ((bs.pair i).comp flagTestProgram).cond ((l.pair r).comp cullEqualProgram)
    (const_computes [false])
  have lift (u v : Bool) : [if u then v else false] = if u then [v] else [false] := by
    cases u <;> rfl
  simpa only [twigTest,Function.comp_def,lift] using h

theorem twig_test (rs : TwigData) (x i : ℕ) (bs : Tape) :
    twigTest (pairBits (pairBits (x.bits,twigTable rs),pairBits (i.bits,flagWords bs))) =
      twigHit rs x (i,bs) := by
  simp only [twigTest,extractPrefix_pairBits,discardPrefix_pairBits,flag_test,twig_fetch,
    twig_compare,twigHit]
  cases bs[x]?.getD false <;> rfl

theorem twig_miss (rs : TwigData) (x : ℕ) (tags : List (ℕ × Tape)) :
    WordList.Find.run twigTest (pairBits (pairBits (x.bits,twigTable rs),twigPairs tags)) = [] ↔
      ¬ tags.any (twigHit rs x) = true := by
  rw [twigPairs,WordList.Find.run_encode,BinaryOpeningActivity.optionEncode_nil_iff,
    List.find?_eq_none,List.any_eq_true]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,not_exists,not_and]
  simp only [Prod.forall,twig_test]

noncomputable def twigCell (x : Tape) :=
  let v := extractPrefix x
  let t := discardPrefix v
  let i := discardPrefix x
  let f := WordList.Find.run twigTest (pairBits (pairBits (i,discardPrefix t),extractPrefix t))
  if flagTest (pairBits (extractPrefix v,i)) then [decide (f = [])] else [false]

noncomputable def twigCellProgram : PolyComputes twigCell := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have t := a.comp b
  have f := ((b.pair (t.comp b)).pair (t.comp a)).comp (WordList.Find.run_computes twigTestProgram)
  have p := (((a.comp a).pair b).comp flagTestProgram).cond (f.comp isEmpty_computes)
    (const_computes [false])
  simpa only [twigCell,Function.comp_def] using p

def twigInput (bs : Tape) (tags : List (ℕ × Tape)) (rs : TwigData) :=
  pairBits (flagWords bs,pairBits (twigPairs tags,twigTable rs))

theorem twig_cell (bs : Tape) (tags : List (ℕ × Tape)) (rs : TwigData) (i : ℕ) :
    twigCell (pairBits (twigInput bs tags rs,i.bits)) =
      [bs[i]?.getD false && !(tags.any (twigHit rs i))] := by
  simp only [twigCell,twigInput,extractPrefix_pairBits,discardPrefix_pairBits,flag_test]
  cases bs[i]?.getD false
  · rfl
  · simp only [if_true,Bool.true_and,List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp [twig_miss]

noncomputable def twigRun (x : Tape) :=
  WordList.mapWith twigCell (pairBits (x,WordList.Indices.run (extractPrefix x)))

noncomputable def twigProgram : PolyComputes twigRun := by
  have p := (id_computes.pair (extractPrefix_computes.comp WordList.Indices.run_computes)).comp
    (WordList.mapWith_computes twigCellProgram)
  simpa only [twigRun,Function.comp_def,id_eq] using p

theorem twig_run (bs : Tape) (tags : List (ℕ × Tape)) (rs : TwigData) :
    twigRun (twigInput bs tags rs) = flagWords (twigMask bs tags rs) := by
  have e : extractPrefix (twigInput bs tags rs) = flagWords bs := extractPrefix_pairBits _ _
  simp only [twigRun,e,flagWords,WordList.Indices.run_encode,List.length_map,WordList.mapWith_encode,
    List.map_map,Function.comp_def,twig_cell,twigMask]

noncomputable def twigCap : Polynomial ℕ :=
  let c := Polynomial.X
  2*(4*c)+1+2*(c*(2*(2*c+1+4*c)+2))+1+c*(2*(2*(4*c)+1+c*(2*(c+1)+2))+2)

theorem twig_length (c : ℕ) (bs : Tape) (ts : List (ℕ × Tape)) (rs : TwigData)
    (hb : bs.length ≤ c) (ht : ts.length ≤ c) (hr : rs.length ≤ c)
    (it : ∀ t ∈ ts, t.1 ≤ c ∧ t.2.length ≤ c)
    (ir : ∀ r ∈ rs, r.1.length ≤ c ∧ r.2.length ≤ c ∧ ∀ x ∈ r.2, x ≤ c) :
    (twigInput bs ts rs).length ≤ twigCap.eval c := by
  have t : (twigPairs ts).length ≤ c*(2*(2*c+1+4*c)+2) := by
    refine (WordList.encode_le_bound _ (2*c+1+4*c) ?_).trans ?_
    · intro w hw
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
      obtain ⟨x,y⟩ := it p hp
      rw [pairBits_length,spool_mask]
      dsimp only
      have := WordList.Indices.bits_length_le p.1
      omega
    · rw [List.length_map]; gcongr
  have r : (twigTable rs).length ≤ c*(2*(2*(4*c)+1+c*(2*(c+1)+2))+2) := by
    refine (WordList.encode_le_bound _ (2*(4*c)+1+c*(2*(c+1)+2)) ?_).trans ?_
    · intro w hw
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
      obtain ⟨x,y,z⟩ := ir p hp
      rw [pairBits_length,spool_mask]
      refine Nat.add_le_add (by omega) ((WordList.encode_le_bound _ (c+1) ?_).trans ?_)
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
        exact Nat.succ_le_succ ((WordList.Indices.bits_length_le i).trans (z i hi))
      · rw [List.length_map]; gcongr
    · rw [List.length_map]; gcongr
  simp only [twigInput,pairBits_length,spool_mask,twigCap,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X]
  omega

def twigSource (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :=
  let k := (startWord n r).1.1
  let L := (scaleWord k Z).1.2.1
  let M := (thresholdWord B Z 1).1
  let vs := List.finRange n
  let get := (meterMatrix vs read).1
  let grid := (sourceGrid vs get S (count K Z).1 (scaleWord k Z).1.1 L k M).1.1.1
  let ds := (packedDistinct (sourceJobs vs grid.1.2 grid.2).1).1
  let rows := twigRows ds (fun P => (Mix.execute vs B k 1 P L L read).1)
  twigInput (packedMask grid.1.2) (twigTags grid.1.2 (grid.2.map viewPass)) rows

theorem twig_source (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z c : ℕ) (hn : n ≤ c) :
    (twigSource read S B r K Z).length ≤ twigCap.eval c := by
  let k := (startWord n r).1.1
  let L := (scaleWord k Z).1.2.1
  let M := (thresholdWord B Z 1).1
  obtain ⟨_,t,h⟩ := twig_tags read S k K Z L M
  obtain ⟨_,s,d⟩ := twig_children read S B k K Z L M
  refine twig_length c _ _ _ (by simpa [packedMask] using hn) (t.trans hn) (s.trans hn) ?_ ?_
  · intro x hx
    obtain ⟨a,b⟩ := h x hx
    exact ⟨a.le.trans hn,b.le.trans hn⟩
  · intro x hx
    obtain ⟨a,b,v⟩ := d x hx
    exact ⟨a.le.trans hn,b.le.trans hn,fun i hi => (v i hi).le.trans hn⟩

theorem twig_machine (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask read S B r K Z
    let x := twigSource read S B r K Z
    let jobs := (UnitBox.wireSplit a.v).2
    ∃ (H : Finset (Fin n)) (ys : List ℚ),
      twigRun x = flagWords (packedMask H) ∧
      limbRun (limbInput a.k a.Z (min B n) (packedMask H) a.qs ys) = jobs ∧
      (UnitBox.wireRow ys).length ≤ jobs.length := by
  intro a x jobs
  let k := (startWord n r).1.1
  let L := (scaleWord k Z).1.2.1
  let M := (thresholdWord B Z 1).1
  let vs := List.finRange n
  let get := (meterMatrix vs read).1
  let grid := (sourceGrid vs get S (count K Z).1 (scaleWord k Z).1.1 L k M).1.1.1
  let ds := (packedDistinct (sourceJobs vs grid.1.2 grid.2).1).1
  let rows := twigRows ds (fun P => (Mix.execute vs B k 1 P L L read).1)
  obtain ⟨⟨H,eq⟩,ys,h,b,s⟩ := twig_node read S B r K Z
  rw [eq] at h s
  refine ⟨H,ys,?_,(limb_run _ _ _ H _ _ s).trans h,b⟩
  change twigGrid k K Z L (min M n) (packedMask S) (stretchRows (denseRows read)) rows =
    packedMask H at eq
  have e := sprout_clip (packedMask grid.1.2) (256*(128*Z)) M (stretchRows (denseRows read))
  rw [show (packedMask grid.1.2).length = n by simp [packedMask]] at e
  have u : 128*Z = (scaleWord k Z).1.1 := by rw [scaleWord_eq]
  rw [twigGrid,gate_grid read S k K Z L M,e,periphery_mask,u,twig_cover,List.nil_append] at eq
  rw [← eq]
  exact twig_run _ _ _

def twigRequest (a : NodeTask) (i : LimbArgs) :=
  let v := pairBits (trialList a.k,pairBits (trialList (heavyZ a.k a.Z),i.2.2.2.1.bits))
  let t := pairBits (pairBits (i.2.2.2.2.1,(128*a.Z).bits),UnitBox.wireRow a.qs)
  let d := pairBits (v,pairBits (t,UnitBox.wireRow i.2.2.2.2.2))
  pairBits (d,pairBits (sproutContext a i.1 i.2.1,i.2.2.1.bits))

noncomputable def twigExpand (x : Tape) :=
  let d := extractPrefix x
  let v := discardPrefix d
  let t := extractPrefix v
  let p := extractPrefix t
  let mask := twigRun (extractPrefix p)
  let u := pairBits (pairBits (mask,discardPrefix p),discardPrefix t)
  pairBits (pairBits (extractPrefix d,pairBits (u,discardPrefix v)),discardPrefix x)

noncomputable def twigExpandProgram : PolyComputes twigExpand := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have v := a.comp b
  have t := v.comp a
  have p := t.comp a
  have m := (p.comp a).comp twigProgram
  have u := (m.pair (p.comp b)).pair (t.comp b)
  have f := ((a.comp a).pair (u.pair (v.comp b))).pair b
  simpa only [twigExpand,Function.comp_def] using f

theorem twig_expand (a : NodeTask) (L B M D : ℕ) (x bs : Tape) (ys : List ℚ)
    (h : twigRun x = flagWords bs) :
    twigExpand (twigRequest a (L,B,M,D,x,ys)) = limbRequest a (L,B,M,D,bs,ys) := by
  simp only [twigExpand,twigRequest,limbRequest,limbInput,extractPrefix_pairBits,
    discardPrefix_pairBits,h]

noncomputable def twigBound : Polynomial ℕ := limbCap + 16*twigCap

def twigValid (a : NodeTask) (i : LimbArgs) :=
  limbJoin (twigExpand (twigRequest a i)) =
    cullRequest a (i.1,i.2.1,i.2.2.1,(UnitBox.wireSplit a.v).2) ∧
  sproutValid a (cullData a i.1 i.2.1 i.2.2.1 (UnitBox.wireSplit a.v).2)

theorem twig_supply (G : SignedGraph (Fin n)) (r : ℕ) (a : NodeTask) (ha : a ∈ runTasks G r)
    (L B M : ℕ) (jobs : Tape) (ok : sproutValid a (cullData a L B M jobs)) :
    ∃ i, twigValid a i ∧ limbJoin (twigExpand (twigRequest a i)) = cullRequest a (L,B,M,jobs) ∧
      (twigRequest a i).length ≤ twigBound.eval (nodeCap a) := by
  have ej : (UnitBox.wireSplit a.v).2 = jobs := by
    rw [ok.2.2.2.1,← reply_pair,UnitBox.wire_split]
    rfl
  have h := repack_run G r a ha
  have len := (cull_length a (L,B,M,jobs)).trans (sprout_length a _ h ok)
  obtain ⟨hk,_,_,hj⟩ := sprout_valid a _ ok
  have j : jobs.length ≤ nodeCap a := by
    change jobs.length ≤ a.v.length at hj
    unfold nodeCap bundleCap
    omega
  obtain ⟨w,S,D,K,Z,ea⟩ := weave_run G r a ha
  have hn : n ≤ nodeCap a := by
    have e : a.bs.length = n := by
      rw [ea]
      change (packedMask S).length = n
      simp [packedMask]
    unfold nodeCap bundleCap denseCap flagCap
    omega
  have z : a.Z ≤ nodeCap a := by unfold nodeCap bundleCap denseCap flagCap; omega
  have q : (UnitBox.wireRow a.qs).length ≤ nodeCap a := by unfold nodeCap bundleCap denseCap flagCap; omega
  let x := twigSource w S D r K Z
  have aux : ∃ (H : Finset (Fin n)) (ys : List ℚ),
      twigRun x = flagWords (packedMask H) ∧
      limbRun (limbInput a.k a.Z (min D n) (packedMask H) a.qs ys) = jobs ∧
      (UnitBox.wireRow ys).length ≤ jobs.length := by
    rw [← ej,ea]
    exact twig_machine w S D r K Z
  obtain ⟨H,ys,mask,eq,b⟩ := aux
  let i : LimbArgs := (L,B,M,min D n,x,ys)
  have e : limbJoin (twigExpand (twigRequest a i)) = cullRequest a (L,B,M,jobs) := by
    unfold i
    rw [twig_expand _ _ _ _ _ _ _ _ mask]
    simp only [limbJoin,limbRequest,extractPrefix_pairBits,discardPrefix_pairBits,eq,cullRequest]
  refine ⟨i,?_,e,?_⟩
  · rw [twigValid,ej]
    exact ⟨e,ok⟩
  · have hx : x.length ≤ twigCap.eval (nodeCap a) := twig_source w S D r K Z _ hn
    have r := limb_length _ _ _ _ [] _ _ hk z ((min_le_right D n).trans hn) (Nat.zero_le _) q (b.trans j)
    simp only [twigRequest,i,cullRequest,pairBits_length,twigBound,limbCap,Polynomial.eval_mul,
      Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_X,
      Polynomial.eval_one,limbInput,spool_mask,List.length_nil] at len r ⊢
    omega

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def twigBatchProgram :
    PolyComputes ((((((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) ∘ sproutMake) ∘ cullMake) ∘ limbJoin) ∘ twigExpand) :=
  twigExpandProgram.comp limbBatchProgram

theorem twig_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := twigBatchProgram.time.comp twigBound
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂
      (preparedCost twigBatchProgram twigValid twigRequest)
      (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  apply prepared_rate twigBatchProgram twigBound twigValid twigRequest G ε he q
  intro r a ha
  obtain ⟨L,B,M,jobs,ok,read,S,ds,hq,hb,hm⟩ := cull_actual G r a ha
  have h := repack_run G r a ha
  obtain ⟨i,vi,eq,len⟩ := twig_supply G r a ha L B M jobs ok
  refine ⟨i,vi,?_,len⟩
  rw [Function.comp_apply,Function.comp_apply,eq,Function.comp_apply,cull_make a _ read S hq hb,Function.comp_apply,
    sprout_make a (cullFields a (L,B,M,jobs)) ok read S ds hq hb hm]
  exact weave_word a L (sproutList a (cullData a L B M jobs)) h ok.2.2.2.2


#print axioms twigIds
#print axioms twigTable
#print axioms twigPairs
#print axioms twigKey
#print axioms twigKeyProgram
#print axioms twigFetch
#print axioms twigFetchProgram
#print axioms twig_fetch
#print axioms twig_compare
#print axioms twigTest
#print axioms twigTestProgram
#print axioms twig_test
#print axioms twig_miss
#print axioms twigCell
#print axioms twigCellProgram
#print axioms twigInput
#print axioms twig_cell
#print axioms twigRun
#print axioms twigProgram
#print axioms twig_run
#print axioms twigCap
#print axioms twig_length
#print axioms twigSource
#print axioms twig_source
#print axioms twig_machine
#print axioms twigRequest
#print axioms twigExpand
#print axioms twigExpandProgram
#print axioms twig_expand
#print axioms twigBound
#print axioms twigValid
#print axioms twig_supply
#print axioms twigBatchProgram
#print axioms twig_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
