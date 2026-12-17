import PBole
import CorrelationClustering.AstraDeviceStateRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000

theorem pulse_words (ws : List Tape) : stateWords ws = WordList.encode ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [stateWords,ih]
    rfl

theorem pulse_begin (r : ℕ) (f : BarkFrame n) : stateBegin r f = rindBegin r f := by
  simp only [stateBegin,stateFlags,stateTicks,pulse_words,petal_wire]
  rfl

theorem pulse_ids (v : List ℕ) : stateIds v = twigIds v := by
  rw [stateIds,pulse_words]
  rfl

theorem pulse_batch (r : ℕ) (f : BarkFrame n) (ps : List (Finset (Fin n))) (ys : List (List ℕ)) :
    stateBatch r f ps ys =
      pairBits (rindBegin r f,pairBits (harvestList (ps.map packedMask),crownWords ys)) := by
  simp only [stateBatch,pulse_begin,stateMasks,stateReplies,show stateIds = twigIds from funext pulse_ids,stateFlags,pulse_words,
    harvestList,List.map_map,Function.comp_def]
  rfl

noncomputable def pulseEmpty {f g h : Tape → Tape} (p : PolyComputes f)
    (q : PolyComputes g) (t : PolyComputes h) :
    PolyComputes (fun x => if f x = [] then g x else h x) := by
  simpa only [Function.comp_def,decide_eq_true_eq] using (p.comp isEmpty_computes).cond q t

def pulseCall (x : Tape) :=
  let v := extractPrefix x
  let d := discardPrefix x
  let s := discardPrefix v
  let flags := extractPrefix (discardPrefix d)
  if s = [] then [false,false] ++ WordList.mapWith (fun _ => []) (pairBits ([],flags))
  else [false,true] ++ pairBits (pairBits (extractPrefix v,WordList.tail s),d)

noncomputable def pulseCallProgram : PolyComputes pulseCall := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have s := a.comp b
  have flags := (b.comp b).comp a
  have leaf := (const_computes [false,false]).append (((const_computes []).pair flags).comp (WordList.mapWith_computes (const_computes [])))
  have down := (const_computes [false,true]).append (((a.comp a).pair (s.comp WordList.tail_computes)).pair b)
  have p := pulseEmpty s leaf down
  unfold pulseCall
  dsimp only [Function.comp_def] at p ⊢
  exact p

theorem pulse_call (r B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (a : Sap n) (st : List (BarkCont n)) :
    pulseCall (crownInput (packedMask S) B s K Z (sapData r a.dst)) =
      stateHead r (.call B k s S K Z a st) := by
  have len : (packedMask S).length = n := by simp [packedMask]
  cases s with
  | zero =>
    simp only [pulseCall,crownInput,extractPrefix_pairBits,discardPrefix_pairBits,stateHead,
      stateTicks,pulse_words,flagWords,WordList.mapWith_encode,List.map_map,Function.comp_def,
      List.map_const',len]
    rfl
  | succ s =>
    have e : trialList (s+1) = WordList.cons [] (trialList s) := by
      rw [trialList,List.replicate_succ]
      rfl
    simp only [pulseCall,crownInput,extractPrefix_pairBits,discardPrefix_pairBits,stateHead,
      pulse_begin,e,WordList.cons_ne_nil,if_false,WordList.tail_cons]
    rfl

noncomputable def pulseLeaf (ticks : Tape) :=
  WordList.mapWith (fun x => true::discardPrefix x) (pairBits ([],WordList.Indices.run ticks))

noncomputable def pulseLeafProgram : PolyComputes pulseLeaf := by
  have p := ((const_computes []).pair WordList.Indices.run_computes).comp
    (WordList.mapWith_computes (discardPrefix_computes.comp (prefix_computes true)))
  unfold pulseLeaf
  simpa only [Function.comp_def] using p

theorem pulse_leaf (n : ℕ) : pulseLeaf (stateTicks n) = stateIds (barkVec (n := n) id) := by
  simp only [pulseLeaf,stateTicks,pulse_words,WordList.Indices.run_encode,List.length_replicate,
    WordList.mapWith_encode,pulse_ids,twigIds,barkVec,← List.map_coe_finRange,List.map_map,
    Function.comp_def,id_eq,discardPrefix_pairBits]

def pulsePoint (x : Tape) := discardPrefix (discardPrefix (discardPrefix x))

noncomputable def pulsePointProgram : PolyComputes pulsePoint :=
  (discardPrefix_computes.comp discardPrefix_computes).comp discardPrefix_computes

noncomputable def pulseScale (x : Tape) :=
  let data := discardPrefix x
  let z := discardPrefix (extractPrefix data)
  let flags := extractPrefix (discardPrefix data)
  pairBits (stemBits (WordList.lengthBits flags),z)

noncomputable def pulseScaleProgram : PolyComputes pulseScale := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have flags := (b.comp b).comp a
  have p := ((flags.comp WordList.lengthBits_computes).comp stemBitsProgram).pair ((b.comp a).comp b)
  simpa only [pulseScale,Function.comp_def] using p

theorem pulse_scale (r : ℕ) (f : BarkFrame n) :
    pulseScale (rindBegin r f) = pairBits (stemBits n.bits,trialList f.Z) := by
  have len : (packedMask f.S).length = n := by simp [packedMask]
  simp only [pulseScale,rindBegin,crownInput,extractPrefix_pairBits,discardPrefix_pairBits,
    flagWords,WordList.lengthBits_encode,List.length_map,len]

noncomputable def pulseLight (count : ℕ) (x : Tape) :=
  let u := extractPrefix x
  let flags := discardPrefix x
  let z := stemLight count (pulseScale u)
  pulseCall (pairBits (extractPrefix u,pairBits (pairBits (WordList.lengthBits z,z),
    pairBits (flags,pulsePoint u))))

noncomputable def pulseLightProgram (count : ℕ) : PolyComputes (pulseLight count) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := (a.comp pulseScaleProgram).comp (stemLightProgram count)
  have p := ((a.comp a).pair (((z.comp WordList.lengthBits_computes).pair z).pair
    (b.pair (a.comp pulsePointProgram)))).comp pulseCallProgram
  simpa only [pulseLight,Function.comp_def] using p

theorem pulse_light (r : ℕ) (f : BarkFrame n) (hk : f.k = rounds n)
    (P : Finset (Fin n)) (st : List (BarkCont n)) :
    pulseLight 524288 (pairBits (rindBegin r f,flagWords (packedMask P))) =
      stateHead r (.call f.B f.k f.s P f.p.2.1 f.p.2.1 (sapSame f.w) st) := by
  rw [← pulse_call,pulseLight,extractPrefix_pairBits,discardPrefix_pairBits,pulse_scale,
    stem_light,stem_rounds,BarkFrame.p,hk,scaleWord_eq]
  have z (m : ℕ) : WordList.lengthBits (trialList m) = m.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  simp only [rindBegin,crownInput,pulsePoint,extractPrefix_pairBits,discardPrefix_pairBits,z,sapSame]

noncomputable def pulseHeavy (x : Tape) :=
  let u := extractPrefix x
  let e := discardPrefix x
  let v := e.tail.tail
  let flags := extractPrefix (extractPrefix v)
  let l := discardPrefix (extractPrefix (discardPrefix v))
  let z := stemHeavy (pulseScale u)
  let pt := sapMove (e.tail ++ pulsePoint u)
  pulseCall (pairBits (extractPrefix u,pairBits (pairBits (l,z),pairBits (flags,pt))))

noncomputable def pulseHeavyProgram : PolyComputes pulseHeavy := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have t := b.comp WordOperations.tail_computes
  have v := t.comp WordOperations.tail_computes
  have flags := (v.comp a).comp a
  have l := ((v.comp b).comp a).comp b
  have z := (a.comp pulseScaleProgram).comp stemHeavyProgram
  have pt := (t.append (a.comp pulsePointProgram)).comp sapProgram
  have p := ((a.comp a).pair ((l.pair z).pair (flags.pair pt))).comp pulseCallProgram
  simpa only [pulseHeavy,Function.comp_def] using p

theorem pulse_heavy (hn : 0 < n) (r : ℕ) (f : BarkFrame n) (hk : f.k = rounds n)
    (ys : List (List ℕ)) (ok : SapOK r (f.down ys)) (st : List (BarkCont n)) :
    pulseHeavy (pairBits (rindBegin r f,arborCmd r (some (f.down ys).via))) =
      stateHead r (.call f.B f.k f.s (f.h ys).1 (f.size ys) f.p.2.2 (f.down ys) st) := by
  have pt : pulsePoint (rindBegin r f) = arborVal r (f.down ys).src := by
    simp only [pulsePoint,rindBegin,crownInput,discardPrefix_pairBits]
    rfl
  rw [← pulse_call,pulseHeavy,extractPrefix_pairBits,discardPrefix_pairBits,pt,
    (arbor_cmd r (f.down ys)).2,sap_move r _ hn ok,pulse_scale,stem_heavy,stem_rounds]
  have z : f.p.2.2 = heavyZ (rounds n) f.Z := by rw [BarkFrame.p,hk,scaleWord_eq]
  rw [z]
  change pulseCall (pairBits (extractPrefix (rindBegin r f),pairBits (pairBits
    (discardPrefix (extractPrefix (discardPrefix (shootInput (packedMask (f.h ys).1)
      r f.p.1 (f.size ys) []))),trialList (heavyZ (rounds n) f.Z)),
    pairBits (extractPrefix (extractPrefix (shootInput (packedMask (f.h ys).1)
      r f.p.1 (f.size ys) [])),sapResult r (f.down ys))))) = _
  simp only [rindBegin,crownInput,extractPrefix_pairBits,discardPrefix_pairBits,shootInput,sapResult]

def pulseBatch (u masks replies : Tape) := pairBits (u,pairBits (masks,replies))

noncomputable def pulsePop (x : Tape) :=
  let v := extractPrefix x
  let st := discardPrefix x
  let c := WordList.head st
  let tail := WordList.tail st
  let f := extractPrefix c.tail
  let p := discardPrefix c.tail
  let ys := discardPrefix p
  let next := pulseBatch f (extractPrefix p) (ys ++ WordList.cons v [])
  let done := knotExit (pairBits (f,pairBits (ys,v)))
  if st = [] then pairBits ([true,true,true] ++ v,[])
  else if c.head?.getD false then pairBits ([true,false] ++ next,tail)
  else pairBits ([true,true,false] ++ done,tail)

noncomputable def pulsePopProgram : PolyComputes pulsePop := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have c := b.comp WordList.head_computes
  have tail := b.comp WordList.tail_computes
  have t := c.comp WordOperations.tail_computes
  have f := t.comp a
  have p := t.comp b
  have ys := p.comp b
  have z := const_computes []
  have next := f.pair ((p.comp a).pair (ys.append (WordList.cons_computes a z)))
  have done := (f.pair (ys.pair a)).comp knotExitProgram
  have l := ((const_computes [true,false]).append next).pair tail
  have h := ((const_computes [true,true,false]).append done).pair tail
  have stop := ((const_computes [true,true,true]).append a).pair z
  have prog := pulseEmpty b stop ((c.comp BitMachine.head_computes).cond l h)
  unfold pulsePop
  dsimp only [Function.comp_def,pulseBatch] at prog ⊢
  exact prog

def pulseBody (r : ℕ) (x : BarkState n) :=
  pairBits (stateHead r x,stateStack r (boleStack x))

theorem pulse_cons (r : ℕ) (c : BarkCont n) (st : List (BarkCont n)) :
    stateStack r (c::st) = WordList.cons (stateCont r c) (stateStack r st) := by
  rfl

theorem pulse_append (ys : List (List ℕ)) (v : List ℕ) :
    crownWords (ys ++ [v]) = crownWords ys ++ WordList.cons (twigIds v) [] := by
  rw [crownWords,List.map_append,WordList.encode_append]
  rfl

theorem pulse_pop (r : ℕ) (v : List ℕ) (st : List (BarkCont n)) (ok : BoleStack r st) :
    pulsePop (pairBits (stateIds v,stateStack r st)) = pulseBody r (knotStep (.done v st)).1 := by
  cases st with
  | nil =>
    simp only [pulsePop,extractPrefix_pairBits,discardPrefix_pairBits,
      show stateStack (n := n) r [] = [] from rfl,if_true]
    rfl
  | cons c st =>
    rw [pulsePop,extractPrefix_pairBits,discardPrefix_pairBits,pulse_cons,if_neg (WordList.cons_ne_nil _ _),
      WordList.head_cons,WordList.tail_cons]
    cases c with
    | light f ps ys =>
      change _ = pulseBody r (.feed f ps (ys ++ [v]) st)
      simp only [pulseBody,stateHead,boleStack,stateCont,pulse_batch,List.tail_cons,
        List.head?_cons,Option.getD_some,if_true,extractPrefix_pairBits,discardPrefix_pairBits,
        pulse_ids,pulse_append,pulseBatch]
      rfl
    | heavy f ys =>
      have ctx : RindFrame r st.length f := ok.1
      change _ = pulseBody r (.done (knotReturn f ys v) st)
      simp only [pulseBody,stateHead,boleStack,stateCont,pulse_batch,List.tail_cons,
        List.head?_cons,Option.getD_some,Bool.false_eq_true,if_false,extractPrefix_pairBits,
        discardPrefix_pairBits,pulse_ids]
      change pairBits ([true,true,false] ++ knotExit (knotInput (rindBegin r f) ys v),stateStack r st) = _
      rw [knot_exit r st.length f ctx]
      rfl

noncomputable def pulseFeed (count : ℕ) (x : Tape) :=
  let ticks := extractPrefix x
  let body := discardPrefix x
  let st := discardPrefix body
  let d := extractPrefix body
  let u := extractPrefix d
  let ms := extractPrefix (discardPrefix d)
  let ys := discardPrefix (discardPrefix d)
  let left := pulseBatch u (WordList.tail ms) ys
  let first := pulseLight count (pairBits (u,WordList.head ms))
  let es := crownFinish (pairBits (u,pairBits (ticks,ys)))
  let join := knotExit (pairBits (u,pairBits (ys,[])))
  let heavy := pulseHeavy (pairBits (u,WordList.head es))
  if ms = [] then
    if es = [] then pairBits ([true,true,false] ++ join,st)
    else pairBits (heavy,WordList.cons (false::d) st)
  else pairBits (first,WordList.cons (true::left) st)

noncomputable def pulseFeedProgram (count : ℕ) : PolyComputes (pulseFeed count) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have st := b.comp b
  have d := b.comp a
  have u := d.comp a
  have ms := (d.comp b).comp a
  have ys := (d.comp b).comp b
  have left := u.pair ((ms.comp WordList.tail_computes).pair ys)
  have first := (u.pair (ms.comp WordList.head_computes)).comp (pulseLightProgram count)
  have es := (u.pair (a.pair ys)).comp crownFinishProgram
  have join := (u.pair (ys.pair (const_computes []))).comp knotExitProgram
  have heavy := (u.pair (es.comp WordList.head_computes)).comp pulseHeavyProgram
  have stop := ((const_computes [true,true,false]).append join).pair st
  have right := heavy.pair (WordList.cons_computes (d.comp (prefix_computes false)) st)
  have push := first.pair (WordList.cons_computes (left.comp (prefix_computes true)) st)
  have prog := pulseEmpty ms (pulseEmpty es stop right) push
  unfold pulseFeed
  dsimp only [Function.comp_def,pulseBatch] at prog ⊢
  exact prog

theorem pulse_push (r : ℕ) (f : BarkFrame n) (hk : f.k = rounds n)
    (P : Finset (Fin n)) (ps : List (Finset (Fin n))) (ys : List (List ℕ))
    (st : List (BarkCont n)) :
    pulseFeed 524288 (pairBits (stateTicks r,pairBits (stateBatch r f (P::ps) ys,stateStack r st))) =
      pulseBody r (knotStep (.feed f (P::ps) ys st)).1 := by
  have eq : harvestList ((P::ps).map packedMask) =
      WordList.cons (flagWords (packedMask P)) (harvestList (ps.map packedMask)) := rfl
  rw [pulseFeed,pulse_batch]
  simp only [extractPrefix_pairBits,discardPrefix_pairBits,eq,WordList.cons_ne_nil,if_false,
    WordList.head_cons,WordList.tail_cons,pulse_light r f hk P (.light f ps ys::st)]
  change _ = pulseBody r (.call f.B f.k f.s P f.p.2.1 f.p.2.1 (sapSame f.w) (.light f ps ys::st))
  rw [pulseBody,boleStack,pulse_cons,stateCont,pulse_batch]
  rfl

theorem pulse_finish (hn : 0 < n) (r : ℕ) (f : BarkFrame n) (ys : List (List ℕ))
    (st : List (BarkCont n)) (safe : RindSafe r (.feed f [] ys st)) :
    pulseFeed 524288 (pairBits (stateTicks r,pairBits (stateBatch r f [] ys,stateStack r st))) =
      pulseBody r (knotStep (.feed f [] ys st)).1 := by
  have reached := rind_heavy hn r f ys st safe
  obtain ⟨ctx,eq,_⟩ := safe
  simp only [crownLabels,List.map_nil,List.append_nil] at eq
  subst ys
  have cmd := rind_finish_event r st.length f ctx
  unfold rindEnd at cmd
  have ticks : stateTicks r = trialList r := pulse_words _
  have em : harvestList ([] : List Tape) = [] := rfl
  rw [pulseFeed,pulse_batch,ticks,knotStep]
  simp only [extractPrefix_pairBits,discardPrefix_pairBits,List.map_nil,em,if_true,cmd]
  by_cases hh : 1 < (f.h f.answers).2.card
  · rw [barkStep,if_pos hh] at reached
    have ok : SapOK r (f.down f.answers) := reached.2.1
    have e : crownAction (f.h f.answers) f.p.1 = [some (f.down f.answers).via] := by
      rw [crownAction,if_pos hh]
      rfl
    rw [if_pos hh,barkStep,if_pos hh,e,List.map_cons,List.map_nil,WordList.encode,
      if_neg (WordList.cons_ne_nil _ _),WordList.head_cons,
      pulse_heavy hn r f ctx.2.1 f.answers ok (.heavy f f.answers::st)]
    rw [pulseBody,boleStack,pulse_cons,stateCont,pulse_batch]
    rfl
  · rw [if_neg hh,crownAction,if_neg hh,List.map_nil,WordList.encode,if_pos rfl]
    have join := knot_exit r st.length f ctx f.answers []
    change pairBits ([true,true,false] ++ knotExit (knotInput (rindBegin r f) f.answers []),_) = _
    rw [join,pulseBody,stateHead,boleStack,pulse_ids]
    rfl

noncomputable def pulseTick (count : ℕ) (x : Tape) :=
  let ticks := extractPrefix x
  let body := discardPrefix x
  let st := discardPrefix body
  let h := extractPrefix body
  let v := h.tail.tail
  let start := pulseBatch v (crownStart v) []
  let step := if h.head?.getD false then
      if h.tail.head?.getD false then
        if v.head?.getD false then body else pulsePop (pairBits (v.tail,st))
      else pulseFeed count (pairBits (ticks,pairBits (v,st)))
    else if h.tail.head?.getD false then pairBits ([true,false] ++ start,st)
    else pairBits ([true,true,false] ++ pulseLeaf v,st)
  pairBits (ticks,step)

noncomputable def pulseTickProgram (count : ℕ) : PolyComputes (pulseTick count) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have t := WordOperations.tail_computes
  have h := b.comp a
  have st := b.comp b
  have v := (h.comp t).comp t
  have start := v.pair ((v.comp crownStartProgram).pair (const_computes []))
  have pop := ((v.comp t).pair st).comp pulsePopProgram
  have feed := (a.pair (v.pair st)).comp (pulseFeedProgram count)
  have leaf := ((const_computes [true,true,false]).append (v.comp pulseLeafProgram)).pair st
  have enter := ((const_computes [true,false]).append start).pair st
  have k := (h.comp t).comp BitMachine.head_computes
  have ret := (v.comp BitMachine.head_computes).cond b pop
  have step := (h.comp BitMachine.head_computes).cond (k.cond ret feed) (k.cond enter leaf)
  have p := a.pair step
  unfold pulseTick
  dsimp only [Function.comp_def,pulseBatch] at p ⊢
  exact p

theorem pulse_tape (r : ℕ) (x : BarkState n) :
    stateTape r x = pairBits (stateTicks r,pulseBody r x) := rfl

theorem pulse_step (hn : 0 < n) (r : ℕ) (x : BarkState n) (safe : RindSafe r x)
    (saved : BoleStack r (boleStack x)) :
    pulseTick 524288 (stateTape r x) = stateTape r (knotStep x).1 := by
  rw [pulse_tape,pulse_tape,pulseTick]
  simp only [pulseBody,extractPrefix_pairBits,discardPrefix_pairBits]
  apply congrArg (fun w => pairBits (stateTicks r,w))
  cases x with
  | halt v => rfl
  | done v st => exact pulse_pop r v st saved
  | feed f ps ys st =>
    cases ps with
    | nil => exact pulse_finish hn r f ys st safe
    | cons P ps => exact pulse_push r f safe.1.2.1 P ps ys st
  | call B k s S K Z a st =>
    cases s with
    | zero =>
      change pairBits ([true,true,false] ++ pulseLeaf (stateTicks n),stateStack r st) = _
      rw [pulse_leaf]
      rfl
    | succ s =>
      let f : BarkFrame n := ⟨B,k,s,S,K,Z,a.dst⟩
      change pairBits ([true,false] ++ pulseBatch (stateBegin r f) (crownStart (stateBegin r f)) [],
        stateStack r st) = pulseBody r (.feed f f.ds [] st)
      rw [pulse_begin,rind_start_event r st.length f safe.1,pulseBody,stateHead,pulse_batch]
      rfl

noncomputable def pulseOp (x : Tape) := pulseTick 524288 (WordList.Fold.accum x)

noncomputable def pulseOpProgram : PolyComputes pulseOp :=
  WordList.Fold.accum_computes.comp (pulseTickProgram 524288)

theorem pulse_op (G : SignedGraph (Fin n)) (r : ℕ) (hn : 0 < n) (i : ℕ) (w : Tape) :
    WordList.Fold.operation pulseOp [] (stateTape r (rindAt G r i)) w =
      stateTape r (rindAt G r (i+1)) := by
  change pulseTick 524288 (WordList.Fold.accum
    (WordList.Fold.pack [] w (stateTape r (rindAt G r i)))) = _
  have ok := rind_safe G hn r i
  rw [WordList.Fold.accum_pack,pulse_step hn r _ ok (bole_saved G hn r i),knot_step r _ ok,state_next]

noncomputable def pulsePoly : Polynomial ℕ := Polynomial.X + 656*Polynomial.X^14

def pulseLabels (x : Tape) := (extractPrefix (discardPrefix x)).tail.tail.tail

noncomputable def pulseLabelsProgram : PolyComputes pulseLabels := by
  have t := WordOperations.tail_computes
  have p := (((discardPrefix_computes.comp extractPrefix_computes).comp t).comp t).comp t
  simpa only [pulseLabels,Function.comp_def] using p

noncomputable def pulseRun := pulseLabels ∘ WordList.Fold.run pulseOp pulsePoly

noncomputable def pulseProgram : PolyComputes pulseRun :=
  (WordList.Fold.run_computes pulseOpProgram pulsePoly).comp pulseLabelsProgram

theorem pulse_clock (G : SignedGraph (Fin n)) (r : ℕ) :
    stateClock G r = WordList.Fold.pack
      (WordList.encode (List.replicate (barkFuel n r) [])) [] (stateTape r (barkInitial G r)) := by
  have pack (ws : List Tape) (a : Tape) :
      UnitBox.wirePair (stateWords ws) (UnitBox.wirePair [] a) =
        WordList.Fold.pack (WordList.encode ws) [] a := by
    rw [pulse_words]
    rfl
  exact pack _ _

theorem pulse_run (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    pulseRun (stateClock G r) = twigIds (barkVec (indexedRun G r).1) := by
  have loop := state_loop G r hn (WordList.Fold.operation pulseOp []) (pulse_op G r (by omega))
  let ws : List Tape := List.replicate (barkFuel n r) []
  let a := stateTape r (barkInitial G r)
  have size : 2*(WordList.encode ws).length + 2*([] : Tape).length +
      656*(stateClock G r).length^14 + 2 ≤ pulsePoly.eval (stateClock G r).length := by
    have e : (stateClock G r).length = 2*(WordList.encode ws).length + 2*([] : Tape).length +
        a.length + 2 := by rw [pulse_clock,WordList.Fold.length_pack]
    simp only [pulsePoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,Polynomial.eval_pow]
    omega
  have eq := WordList.Fold.run_encode pulseOp pulsePoly [] a ws
    (656*(stateClock G r).length^14) loop.2 (by rw [← pulse_clock]; exact size)
  have done : ws.foldl (WordList.Fold.operation pulseOp []) a =
      stateTape r (.halt (barkVec (indexedRun G r).1) : BarkState n) := loop.1
  rw [pulseRun,Function.comp_apply,pulse_clock,eq,done,pulseLabels,pulse_tape,
    discardPrefix_pairBits,pulseBody,extractPrefix_pairBits,stateHead,pulse_ids]
  rfl

theorem pulse_machine (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    Nonempty (Turing.TM2OutputsInTime pulseProgram.program.machine
      (stateClock G r) (some (twigIds (barkVec (indexedRun G r).1)))
      (pulseProgram.time.eval (stateClock G r).length)) := by
  rw [← pulse_run G r hn]
  exact ⟨pulseProgram.outputs _⟩

/-- The clock and initial call are inputs. All recursive control and all
saved-frame transfers occur on this one machine. -/
theorem pulse_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let T := pulseProgram.time
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ∃ t ≤ T.eval 674 * n^(800360*⌈1/δ⌉₊*(14*T.natDegree)),
      Nonempty (Turing.TM2OutputsInTime pulseProgram.program.machine
        (stateClock G r) (some (twigIds (barkVec (vectorLabels a.1)))) t)) := by
  intro δ r a T
  obtain ⟨len,eq,approx,_⟩ := state_rate T G ε he q
  refine ⟨len,eq,approx,fun hn => ?_⟩
  have pos : 0 < δ := lt_min he (by norm_num)
  refine ⟨T.eval (stateClock G r).length,state_bound T G δ pos hn,?_⟩
  rw [show vectorLabels a.1 = (indexedRun G r).1 from eq]
  exact pulse_machine G r hn

#print axioms pulse_words
#print axioms pulse_begin
#print axioms pulse_ids
#print axioms pulse_batch
#print axioms pulseEmpty
#print axioms pulseCall
#print axioms pulseCallProgram
#print axioms pulse_call
#print axioms pulseLeaf
#print axioms pulseLeafProgram
#print axioms pulse_leaf
#print axioms pulsePoint
#print axioms pulsePointProgram
#print axioms pulseScale
#print axioms pulseScaleProgram
#print axioms pulse_scale
#print axioms pulseLight
#print axioms pulseLightProgram
#print axioms pulse_light
#print axioms pulseHeavy
#print axioms pulseHeavyProgram
#print axioms pulse_heavy
#print axioms pulseBatch
#print axioms pulsePop
#print axioms pulsePopProgram
#print axioms pulseBody
#print axioms pulse_cons
#print axioms pulse_append
#print axioms pulse_pop
#print axioms pulseFeed
#print axioms pulseFeedProgram
#print axioms pulse_push
#print axioms pulse_finish
#print axioms pulseTick
#print axioms pulseTickProgram
#print axioms pulse_tape
#print axioms pulse_step
#print axioms pulseOp
#print axioms pulseOpProgram
#print axioms pulse_op
#print axioms pulsePoly
#print axioms pulseLabels
#print axioms pulseLabelsProgram
#print axioms pulseRun
#print axioms pulseProgram
#print axioms pulse_clock
#print axioms pulse_run
#print axioms pulse_machine
#print axioms pulse_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
