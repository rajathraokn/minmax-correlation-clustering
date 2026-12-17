import PArbor
import CorrelationClustering.AstraDeviceCrownRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000

def crownMul (x : Tape) :=
  (value (extractPrefix x) * value (discardPrefix (discardPrefix x))).bits

noncomputable def crownMulProgram : PolyComputes crownMul := by
  have b := discardPrefix_computes
  have q := NatOps.mul extractPrefix_computes (b.comp b)
  simpa only [crownMul,Function.comp_def] using q

theorem crown_mul (Z s : ℕ) :
    (List.replicate s []).foldl (WordList.Fold.operation crownMul Z.bits) (1:ℕ).bits =
      (Z^s).bits := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.replicate_add,List.foldl_append,ih,pow_succ']
    simp only [List.replicate_one,List.foldl_cons,List.foldl_nil,WordList.Fold.operation,crownMul,
      extractPrefix_pairBits,discardPrefix_pairBits,value_bits]

noncomputable def crownPower (x : Tape) :=
  WordList.Fold.run crownMul (Polynomial.X^2+Polynomial.X+2)
    (WordList.Fold.pack (discardPrefix x) (extractPrefix x) (1:ℕ).bits)

noncomputable def crownPowerProgram : PolyComputes crownPower := by
  have pack := WordList.Fold.pack_computes discardPrefix_computes extractPrefix_computes
    (const_computes (1:ℕ).bits)
  have f := pack.comp (WordList.Fold.run_computes crownMulProgram (Polynomial.X^2+Polynomial.X+2))
  simpa only [crownPower,Function.comp_def] using f

theorem crown_pow (Z s : ℕ) :
    crownPower (pairBits (Z.bits,trialList s)) = (Z^s).bits := by
  rw [crownPower,extractPrefix_pairBits,discardPrefix_pairBits,trialList,
    WordList.Fold.run_encode _ _ _ _ _ (Z.size*s+1)]
  · exact crown_mul Z s
  · intro j
    rw [List.take_replicate,crown_mul]
    exact (crown_power Z _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (by omega)) _)
  · have e : (WordList.encode (List.replicate s [])).length = 2*s := trial_size s
    rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_ofNat,WordList.Fold.length_pack,e,Nat.size_eq_bits_len]
    nlinarith

noncomputable def crownClip (x : Tape) :=
  let v := extractPrefix x
  let B := value (extractPrefix v)
  let A := value (crownPower (discardPrefix v))
  let is := WordList.Indices.run (discardPrefix x)
  WordList.lengthBits (WordList.filterWith stemTest (pairBits ((B*B*A).bits,is)))

noncomputable def crownClipProgram : PolyComputes crownClip := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have B := a.comp a
  have A := (a.comp b).comp crownPowerProgram
  have l := NatOps.mul (NatOps.mul B B) A
  have is := b.comp WordList.Indices.run_computes
  have h := ((l.pair is).comp (WordList.filterWith_computes stemTestProgram)).comp
    WordList.lengthBits_computes
  simpa only [crownClip,Function.comp_def,value_bits] using h

theorem crown_clip (bs : Tape) (B Z s : ℕ) :
    crownClip (pairBits (pairBits (B.bits,pairBits (Z.bits,trialList s)),flagWords bs)) =
      (min (thresholdWord B Z s).1 bs.length).bits := by
  rw [← crown_threshold]
  simp only [crownClip,flagWords,extractPrefix_pairBits,discardPrefix_pairBits,crown_pow,
    WordList.lengthBits_encode,value_bits,WordList.Indices.run_encode,List.length_map,
    WordList.filterWith_encode,List.filter_map,Function.comp_def,stemTest,stemTally]

def crownInput (bs : Tape) (B s K Z : ℕ) (point : List ℚ) :=
  pairBits (pairBits (B.bits,trialList s),pairBits (pairBits (K.bits,trialList Z),
    pairBits (flagWords bs,RationalArray.encode point)))

noncomputable def crownScale (k z : Tape) :=
  (524288*k.length*value (WordList.lengthBits z)).bits

noncomputable def crownScaleProgram {f g : Tape → Tape} (p : PolyComputes f)
    (q : PolyComputes g) : PolyComputes (fun x => crownScale (f x) (g x)) := by
  have K := p.comp UnaryResources.lengthBits_computes
  have Z := q.comp WordList.lengthBits_computes
  have l := NatOps.mul (NatOps.mul (const_computes (524288:ℕ).bits) K) Z
  simpa only [crownScale,Function.comp_def,UnaryResources.lengthBits_eq,value_bits] using l

noncomputable def crownSeed (x : Tape) :=
  let v := extractPrefix x
  let d := discardPrefix x
  let t := extractPrefix d
  let z := discardPrefix t
  let pt := discardPrefix d
  let flags := extractPrefix pt
  let k := stemBits (WordList.lengthBits flags)
  let l := crownScale k z
  let cap := crownClip (pairBits (pairBits (extractPrefix v,
    pairBits (WordList.lengthBits z,discardPrefix v)),flags))
  let rounds := WordList.repeatWords (pairBits (k,[]))
  let row := pairBits (flags,vineBase pt)
  let data := pairBits (UnaryResources.lengthBits k,pairBits (extractPrefix t,pairBits (z,row)))
  pairBits (pairBits (rounds,pairBits (l,cap)),data)

noncomputable def crownSeedProgram : PolyComputes crownSeed := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have t := b.comp a
  have z := t.comp b
  have pt := b.comp b
  have flags := pt.comp a
  have k := (flags.comp WordList.lengthBits_computes).comp stemBitsProgram
  have K := k.comp UnaryResources.lengthBits_computes
  have Z := z.comp WordList.lengthBits_computes
  have l := crownScaleProgram k z
  have cap := (((a.comp a).pair (Z.pair (a.comp b))).pair flags).comp crownClipProgram
  have rounds := (k.pair (const_computes [])).comp WordList.repeatWords_computes
  have row := flags.pair (pt.comp vineBaseProgram)
  have data := K.pair ((t.comp a).pair (z.pair row))
  have p := (rounds.pair (l.pair cap)).pair data
  simpa only [crownSeed,Function.comp_def] using p

def crownRequest (w : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :=
  sproutSeed k L (min M n) (denseRequest k K Z (packedMask S) (denseRows w))

theorem crown_seed (w : Query (Fin n)) (S : Finset (Fin n)) (B r s K Z : ℕ)
    (ok : Canopy r (canopyBits n r) w) :
    crownSeed (crownInput (packedMask S) B s K Z (sapData r w)) =
      crownRequest w S (rounds n) K Z (scaleWord (rounds n) Z).1.2.1 (thresholdWord B Z s).1 := by
  have len : (packedMask S).length = n := by simp [packedMask]
  have z : WordList.lengthBits (trialList Z) = Z.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have f : WordList.lengthBits (flagWords (packedMask S)) = n.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map,len]
  have h : vineParent n (sapData r w) = denseRows w := shoot_base r _ w ok
  have t : WordList.repeatWords (pairBits (stemBits n.bits,[])) = trialList (rounds n) := by
    rw [WordList.repeatWords_pair,stem_rounds,trialList]
  simp only [crownSeed,crownScale,crownInput,extractPrefix_pairBits,discardPrefix_pairBits,z,f,t,crown_clip,
    vine_base,len,h,UnaryResources.lengthBits_eq,stem_rounds,value_bits,crownRequest,sproutSeed,
    denseRequest,flagRequest,petal_wire,scaleWord_eq,lightZ]

noncomputable def crownStart := cullFeed ∘ crownSeed

noncomputable def crownStartProgram : PolyComputes crownStart := crownSeedProgram.comp cullFeedProgram

theorem crown_start (w : Query (Fin n)) (S : Finset (Fin n)) (B r s K Z : ℕ)
    (ok : Canopy r (canopyBits n r) w) :
    let k := (startWord n r).1.1
    let L := (scaleWord k Z).1.2.1
    let M := (thresholdWord B Z s).1
    let ds := crownChildren w S k K Z L M
    crownStart (crownInput (packedMask S) B s K Z (sapData r w)) =
      harvestList (ds.map packedMask) := by
  simp only [crownStart,Function.comp_apply,crown_seed _ _ _ _ _ _ _ ok,crownRequest,cull_feed,
    crown_light,crownChildren,(startWord_spec n r).1]

def crownWords (ys : List (List ℕ)) := WordList.encode (ys.map twigIds)

theorem crown_join (w : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) :
    let vs := List.finRange n
    let get := (meterMatrix vs w).1
    let ds := crownChildren w S k K Z L M
    let h := layerHeavy vs get S (count K Z).1 (scaleWord k Z).1.1 L k M child
    twigRun (budJoin (pairBits (crownRequest w S k K Z L M,crownWords (crownLabels ds child)))) =
      flagWords (packedMask h.1) := by
  intro vs get ds h
  have e : crownWords (crownLabels ds child) = budLabels (crownRows w S k K Z L M child) := by
    rw [budLabels,crown_labels]
    rfl
  rw [e]
  simp only [budJoin,crownRequest,extractPrefix_pairBits,discardPrefix_pairBits,bud_feed,cull_feed,
    bud_table _ _ (crown_zip w S k K Z L M child)]
  let p := budPass k K Z L (min M n) (packedMask S) (stretchRows (denseRows w))
  change twigRun (twigInput p.1 p.2 (crownRows w S k K Z L M child)) = _
  rw [twig_run,crown_heavy]

def crownEmit (ticks flags u l : Tape) :=
  if 2 ≤ value l then WordList.encode
    [true :: true :: pairBits (pairBits (flags,u),pairBits (pairBits (ticks,l),[]))] else []

noncomputable def crownEmitProgram {f g h j : Tape → Tape} (p : PolyComputes f)
    (q : PolyComputes g) (t : PolyComputes h) (s : PolyComputes j) :
    PolyComputes (fun x => crownEmit (f x) (g x) (h x) (j x)) := by
  have z := const_computes []
  have a := (q.pair t).pair ((p.pair s).pair z)
  have w := (a.comp (prefix_computes true)).comp (prefix_computes true)
  have d := (NatOps.le (const_computes (2:ℕ).bits) s).cond (WordList.cons_computes w z) z
  simpa only [crownEmit,Function.comp_def,WordList.encode,decide_eq_true_eq,value_bits] using d

noncomputable def crownFinish (x : Tape) :=
  let v := extractPrefix x
  let d := discardPrefix x
  let flags := twigRun (budJoin (pairBits (crownSeed v,discardPrefix d)))
  let data := discardPrefix v
  let z := discardPrefix (extractPrefix data)
  let u := (128*value (WordList.lengthBits z)).bits
  let xs := vineBase (discardPrefix data)
  let l := limbProbe (pairBits (pairBits (flags,u),xs))
  crownEmit (extractPrefix d) flags u l

noncomputable def crownFinishProgram : PolyComputes crownFinish := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have flags := (((a.comp crownSeedProgram).pair (b.comp b)).comp budJoinProgram).comp twigProgram
  have d := a.comp b
  have z := ((d.comp a).comp b).comp WordList.lengthBits_computes
  have u := NatOps.mul (const_computes (128:ℕ).bits) z
  have xs := (d.comp b).comp vineBaseProgram
  have l := ((flags.pair u).pair xs).comp limbProbeProgram
  have p := crownEmitProgram (b.comp a) flags u l
  simpa only [crownFinish,Function.comp_def,value_bits] using p

theorem crown_finish (w : Query (Fin n)) (S : Finset (Fin n)) (B r s K Z : ℕ)
    (ok : Canopy r (canopyBits n r) w) (child : Finset (Fin n) → Result (Fin n)) :
    let vs := List.finRange n
    let get := (meterMatrix vs w).1
    let k := rounds n
    let p := (scaleWord k Z).1
    let M := (thresholdWord B Z s).1
    let ds := crownChildren w S k K Z p.2.1 M
    let h := layerHeavy vs get S (count K Z).1 p.1 p.2.1 k M child
    let x := crownInput (packedMask S) B s K Z (sapData r w)
    let labels := crownWords (crownLabels ds child)
    crownFinish (pairBits (x,pairBits (trialList r,labels))) =
      WordList.encode ((crownAction h p.1).map (arborCmd r)) := by
  intro vs get k p M ds h x labels
  have join : twigRun (budJoin (pairBits (crownSeed x,labels))) = flagWords (packedMask h.1) := by
    unfold x
    rw [crown_seed w S B r s K Z ok]
    exact crown_join w S k K Z p.2.1 M child
  have z : WordList.lengthBits (trialList Z) = Z.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have u : 128*Z = p.1 := by rw [show p = _ from scaleWord_eq k Z]
  have len : (packedMask S).length = n := by simp [packedMask]
  have xv : vineBase (discardPrefix (discardPrefix x)) = UnitBox.wireRow (denseRows w) := by
    unfold x
    rw [crownInput,discardPrefix_pairBits,discardPrefix_pairBits,vine_base,len,petal_wire,
      show vineParent n (sapData r w) = denseRows w from shoot_base r _ w ok]
  have zv : WordList.lengthBits (discardPrefix (extractPrefix (discardPrefix x))) = Z.bits := by
    unfold x
    rw [crownInput,discardPrefix_pairBits,extractPrefix_pairBits,discardPrefix_pairBits,z]
  have act : crownAction h p.1 =
      if 2 ≤ limbCount p.1 (packedMask h.1) (denseRows w) then
        [some (some (h.1,p.1,limbCount p.1 (packedMask h.1) (denseRows w)))] else [] :=
    crown_action w S k K Z p.2.1 M child
  simp only [crownFinish,extractPrefix_pairBits,discardPrefix_pairBits,join,xv,zv,value_bits,
    u,limb_probe,crownEmit,act]
  split <;> rfl

theorem crown_layer_machine (B r s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (a : Sap n)
    (ok : SapOK r a) :
    let k := (startWord n r).1.1
    let L := (scaleWord k Z).1.2.1
    let M := (thresholdWord B Z s).1
    let ds := crownChildren a.dst S k K Z L M
    let child := fun P => indexedExecute (List.finRange n) B k s P L L a.dst
    let x := crownInput (packedMask S) B s K Z (sapData r a.dst)
    let y := pairBits (x,pairBits (trialList r,crownWords (crownLabels ds child)))
    let lead := some a.via :: (ds.map (fun P => arborTree B k s P L L (sapSame a.dst))).flatten
    Nonempty (Turing.TM2OutputsInTime crownStartProgram.program.machine
      x (some (harvestList (ds.map packedMask))) (crownStartProgram.time.eval x.length)) ∧
    ∃ actions tail, arborTree B k (s+1) S K Z a = lead ++ actions ++ tail ∧
      Nonempty (Turing.TM2OutputsInTime crownFinishProgram.program.machine y
        (some (WordList.encode (actions.map (arborCmd r)))) (crownFinishProgram.time.eval y.length)) := by
  intro k L M ds child x y lead
  constructor
  · have e : crownStart x = harvestList (ds.map packedMask) :=
      crown_start a.dst S B r s K Z ok.2.1
    rw [← e]
    exact ⟨crownStartProgram.outputs x⟩
  · let h := layerHeavy (List.finRange n) (meterMatrix (List.finRange n) a.dst).1 S
      (count K Z).1 (scaleWord k Z).1.1 L k M child
    obtain ⟨tail,eq⟩ := crown_layer B k s S K Z a
    refine ⟨crownAction h (scaleWord k Z).1.1,tail,eq,?_⟩
    have e : crownFinish y =
        WordList.encode ((crownAction h (scaleWord k Z).1.1).map (arborCmd r)) := by
      unfold y h ds L k
      rw [(startWord_spec n r).1]
      exact crown_finish a.dst S B r s K Z ok.2.1 child
    rw [← e]
    exact ⟨crownFinishProgram.outputs y⟩

#print axioms crownMul
#print axioms crownMulProgram
#print axioms crown_mul
#print axioms crownPower
#print axioms crownPowerProgram
#print axioms crown_pow
#print axioms crownClip
#print axioms crownClipProgram
#print axioms crown_clip
#print axioms crownInput
#print axioms crownScale
#print axioms crownScaleProgram
#print axioms crownSeed
#print axioms crownSeedProgram
#print axioms crownRequest
#print axioms crown_seed
#print axioms crownStart
#print axioms crownStartProgram
#print axioms crown_start
#print axioms crownWords
#print axioms crown_join
#print axioms crownEmit
#print axioms crownEmitProgram
#print axioms crownFinish
#print axioms crownFinishProgram
#print axioms crown_finish
#print axioms crown_layer_machine
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
