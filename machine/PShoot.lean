import PCanopy
import CorrelationClustering.AstraDeviceShootRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

set_option maxHeartbeats 1500000

/- Claude Code (Fable 5.2, medium) supplied the following three
   generic fold lemmas. Codex checked and specialized them below. -/
theorem prefix_envelope_fold_aux {A B : Type} (op : B → A → B) (enc : ℕ → B) :
    ∀ (ys : List A) (s : ℕ),
      (∀ i < ys.length, ∀ x ∈ ys, op (enc (s + i)) x = enc (s + i + 1)) →
      ∀ j : ℕ, (ys.take j).foldl op (enc s) = enc (s + min j ys.length)
  | [], s, _, j => by
    have e : s + min j 0 = s := by omega
    simp only [List.take_nil, List.foldl_nil, List.length_nil, e]
  | y :: ys, s, h, j => by
    cases j with
    | zero =>
      have e : s + min 0 (ys.length + 1) = s := by omega
      simp only [List.take_zero, List.foldl_nil, List.length_cons, e]
    | succ j =>
      have h0 : op (enc s) y = enc (s + 1) := h 0 (by simp) y (by simp)
      have h' : ∀ i < ys.length, ∀ x ∈ ys,
          op (enc (s + 1 + i)) x = enc (s + 1 + i + 1) := by
        intro i hi x hx
        have e : s + 1 + i = s + (i + 1) := by omega
        rw [e]
        exact h (i + 1) (by simp only [List.length_cons]; omega) x
          (List.mem_cons_of_mem _ hx)
      have ih := prefix_envelope_fold_aux op enc ys (s + 1) h' j
      have e : s + min (j + 1) (y :: ys).length = s + 1 + min j ys.length := by
        simp only [List.length_cons]
        omega
      show (ys.take j).foldl op (op (enc s) y) = _
      rw [h0, ih, e]

theorem prefix_envelope_sum_aux {C : Type} (size : C → ℕ) (N : ℕ) (l : List C) :
    (∀ x ∈ l, size x ≤ N) →
    (l.map (fun x => 2 * size x + 3)).sum ≤ l.length * (2 * N + 3) := by
  induction l with
  | nil =>
    intro _
    simp
  | cons a l ih =>
    intro h
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 : size a ≤ N := h a (by simp)
    have e : (l.length + 1) * (2 * N + 3) = l.length * (2 * N + 3) + (2 * N + 3) := by
      ring
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [e]
    omega

theorem prefix_envelope {A B C : Type} (op : B → A → B) (enc : ℕ → B)
    (xs : List A) (cost : B → ℕ) (rows : ℕ → List C) (size : C → ℕ) (N : ℕ)
    (step : ∀ i < xs.length, ∀ x ∈ xs, op (enc i) x = enc (i+1))
    (cap : ∀ i ≤ xs.length, (rows i).length ≤ N ∧ ∀ x ∈ rows i, size x ≤ N)
    (wire : ∀ i ≤ xs.length, cost (enc i) ≤ 1 + ((rows i).map (fun x => 2 * size x + 3)).sum) :
    xs.foldl op (enc 0) = enc xs.length ∧
    ∀ j : ℕ, cost ((xs.take j).foldl op (enc 0)) ≤ 1 + N * (2*N+3) := by
  have key : ∀ j : ℕ, (xs.take j).foldl op (enc 0) = enc (0 + min j xs.length) := by
    apply prefix_envelope_fold_aux op enc xs 0
    intro i hi x hx
    rw [Nat.zero_add]
    exact step i hi x hx
  constructor
  · have h1 := key xs.length
    have e : 0 + min xs.length xs.length = xs.length := by omega
    rw [List.take_length, e] at h1
    exact h1
  · intro j
    rw [key j]
    have hm : 0 + min j xs.length ≤ xs.length := by omega
    obtain ⟨hlen, hsz⟩ := cap _ hm
    have hw := wire _ hm
    have hsum := prefix_envelope_sum_aux size N _ hsz
    have hmul : (rows (0 + min j xs.length)).length * (2 * N + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul hlen (Nat.le_refl _)
    exact le_trans hw (Nat.add_le_add_left (le_trans hsum hmul) 1)

theorem shoot_wire (js : List ℕ) :
    (addrWords js).length ≤ 1 + (js.map (fun x => 2*x+3)).sum := by
  induction js with
  | nil => simp [addrWords,WordList.length_encode]
  | cons j js ih =>
    simp only [addrWords,WordList.length_encode,List.map_cons,List.sum_cons,List.length_cons,
      ← Nat.size_eq_bits_len] at ih ⊢
    have le : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
    have e : j.bits.length = j.size := Nat.size_eq_bits_len j
    omega

noncomputable def shootOp (x : Tape) :=
  let a := discardPrefix (discardPrefix x)
  true :: pairBits (WordList.lengthBits a,RepeatedAppend.copies (extractPrefix (extractPrefix x)).length a)

noncomputable def shootOpProgram : PolyComputes shootOp := by
  have a := discardPrefix_computes.comp discardPrefix_computes
  have tail := UnaryResources.copy_computes (extractPrefix_computes.comp extractPrefix_computes) a
  exact ((a.comp WordList.lengthBits_computes).pair tail).comp (prefix_computes true)

theorem shoot_copy (xs : List ℕ) (k : ℕ) :
    RepeatedAppend.copies k (addrWords xs) =
      addrWords ((List.range k).flatMap (fun _ => xs)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RepeatedAppend.copies,ih]
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,
      addrWords,List.map_append,WordList.encode_append]

theorem shoot_op (fan pad tick : Tape) (hf : fan.length = vineSize n) (i : ℕ) :
    WordList.Fold.operation shootOp (pairBits (fan,pad)) (addrWords (shootPlan n i)) tick =
      addrWords (shootPlan n (i+1)) := by
  simp only [WordList.Fold.operation,shootOp,extractPrefix_pairBits,discardPrefix_pairBits,hf,shoot_copy]
  rw [shootPlan]
  simp only [addrWords,List.map_cons,WordList.lengthBits_encode,List.length_map]
  rfl

noncomputable def shootLoop (x : Tape) :=
  WordList.Fold.run shootOp (2*Polynomial.X*Polynomial.X+6*Polynomial.X+4) x

noncomputable def shootLoopProgram : PolyComputes shootLoop :=
  WordList.Fold.run_computes shootOpProgram (2*Polynomial.X*Polynomial.X+6*Polynomial.X+4)

theorem shoot_loop (fan pad : Tape) (ticks : List Tape) (hn : 0 < n)
    (hf : fan.length = vineSize n) (hp : (boxCols (List.finRange n) ticks.length).length ≤ pad.length) :
    shootLoop (WordList.Fold.pack (WordList.encode ticks) (pairBits (fan,pad)) (addrWords [0])) =
      addrWords (shootPlan n ticks.length) := by
  let ctx := pairBits (fan,pad)
  let N := (boxCols (List.finRange n) ticks.length).length
  obtain ⟨eq,bd⟩ := prefix_envelope (WordList.Fold.operation shootOp ctx)
    (fun i => addrWords (shootPlan n i)) ticks List.length (shootPlan n) id N
    (fun i _ t _ => shoot_op fan pad t hf i) (shoot_limit n ticks.length hn)
    (fun i _ => shoot_wire _)
  rw [shootLoop,WordList.Fold.run_encode shootOp _ (pairBits (fan,pad)) (addrWords [0]) ticks (1+N*(2*N+3)) bd]
  · exact eq
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
      WordList.Fold.length_pack,pairBits_length]
    unfold N
    nlinarith [Nat.mul_self_le_mul_self hp]

noncomputable def shootCut (cnt pad : Tape) :=
  RawDrop.run (pairBits (UnaryResources.lengthBits (RawDrop.run (pairBits (cnt,pad))),pad))

noncomputable def shootCutProgram {f g : Tape → Tape} (p : PolyComputes f) (q : PolyComputes g) :
    PolyComputes (fun x => shootCut (f x) (g x)) := by
  have t := ((p.pair q).comp RawDrop.run_computes).comp UnaryResources.lengthBits_computes
  have h := (t.pair q).comp RawDrop.run_computes
  simpa only [shootCut,Function.comp_def] using h

theorem shoot_cut (m : ℕ) (pad : Tape) (le : m ≤ pad.length) :
    (shootCut m.bits pad).length = m := by
  rw [shootCut,RawDrop.run_encode,UnaryResources.lengthBits_eq,RawDrop.run_encode,
    List.length_drop,List.length_drop]
  omega

noncomputable def shootExpand (x : Tape) :=
  WordList.flatMapWith WordList.repeatWords x

noncomputable def shootExpandProgram : PolyComputes shootExpand :=
  WordList.flatMapWith_computes WordList.repeatWords_computes

theorem shoot_expand (span : Tape) (hs : span.length = shootSpan n) (r : ℕ) :
    shootExpand (pairBits (span,addrWords (shootPlan n r))) =
      addrWords (shootTags n r) := by
  rw [shootExpand,addrWords,WordList.flatMapWith_encode _ _ _
    (fun w => List.replicate span.length w)]
  · simp only [hs,List.flatMap_map,addrWords,shootTags,List.map_flatMap,List.map_replicate]
  · intro w _
    exact WordList.repeatWords_pair span w

noncomputable def shootMachine (x : Tape) :=
  let m := (extractPrefix x).length
  let ticks := extractPrefix (discardPrefix x)
  let pad := discardPrefix (discardPrefix x)
  let fan := shootCut (vineSize m).bits pad
  let span := shootCut (shootSpan m).bits pad
  let ys := shootLoop (WordList.Fold.pack ticks (pairBits (fan,pad)) (addrWords [0]))
  shootExpand (pairBits (span,ys))

noncomputable def shootMachineProgram : PolyComputes shootMachine := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have m := a.comp UnaryResources.lengthBits_computes
  have pad := b.comp b
  have fan := shootCutProgram (vineSizeProgram m) pad
  have span := shootCutProgram (NatOps.mul m (NatOps.mul m (NatOps.mul m m))) pad
  have ys := (WordList.Fold.pack_computes (b.comp a) (fan.pair pad)
    (const_computes (addrWords [0]))).comp shootLoopProgram
  have h := (span.pair ys).comp shootExpandProgram
  simpa only [shootMachine,shootSpan,Function.comp_def,UnaryResources.lengthBits_eq,value_bits] using h

theorem shoot_machine (bs : Tape) (ticks : List Tape) (point : List ℚ) (hn : 0 < n)
    (hb : bs.length = n) (hp : point.length = (boxCols (List.finRange n) ticks.length).length) :
    shootMachine (pairBits (bs,pairBits (WordList.encode ticks,RationalArray.encode point))) =
      addrWords (shootTags n ticks.length) := by
  let pad := RationalArray.encode point
  have le : (boxCols (List.finRange n) ticks.length).length ≤ pad.length := by
    rw [← hp]
    simp only [pad,RationalArray.encode,WordList.length_encode,List.length_map]
    omega
  have hs : shootSpan n ≤ pad.length := by
    apply le_trans _ le
    rw [(shoot_size n ticks.length).2]
    apply Nat.le_mul_of_pos_left
    cases ticks.length <;> simp [fernWidth]
  have hf : vineSize n ≤ pad.length := by
    apply le_trans _ hs
    have e : n ≤ n*n := Nat.le_mul_of_pos_right _ hn
    have f : n*n ≤ shootSpan n := by
      unfold shootSpan
      exact (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_mul_of_pos_left _ hn)
    unfold vineSize
    rw [Nat.mul_add,Nat.mul_one]
    omega
  simp only [shootMachine,extractPrefix_pairBits,discardPrefix_pairBits,hb]
  rw [shoot_loop _ _ ticks hn (shoot_cut _ pad hf) le]
  exact shoot_expand _ (shoot_cut _ pad hs) _

def shootAddress (m i s : ℕ) (p : ℕ × ℕ) :=
  i + (vineId p*s+1)*shootSpan m

noncomputable def shootAddressProgram {f g h l r : Tape → Tape} (m : PolyComputes f)
    (i : PolyComputes g) (s : PolyComputes h) (a : PolyComputes l) (b : PolyComputes r) :
    PolyComputes (fun x => (shootAddress (value (f x)) (value (g x)) (value (h x))
      (value (l x),value (r x))).bits) := by
  have span := NatOps.mul m (NatOps.mul m (NatOps.mul m m))
  have delta := NatOps.add (NatOps.mul (vineIdProgram a b) s) (const_computes (1 : ℕ).bits)
  have out := NatOps.add i (NatOps.mul delta span)
  simpa only [shootAddress,shootSpan,value_bits] using out

noncomputable def shootQuot (x : Tape) :=
  let v := extractPrefix x
  let p := discardPrefix x
  let z := extractPrefix v
  let t := discardPrefix v
  let i := extractPrefix t
  let s := discardPrefix t
  let d := extractPrefix z
  let point := discardPrefix z
  let j := shootAddress (value (extractPrefix d)) (value i) (value s)
    (value (extractPrefix p),value (discardPrefix p))
  let q := if natEq (pairBits (s,(0:ℕ).bits)) then BinaryRational.encode 0
    else distCell (pairBits (point,j.bits))
  BinaryRational.divWords (pairBits (q,petalWeight (pairBits (d,p))))

noncomputable def shootQuotProgram : PolyComputes shootQuot := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := a.comp a
  have t := a.comp b
  have s := t.comp b
  have d := z.comp a
  have j := shootAddressProgram (d.comp a) (t.comp a) s (b.comp a) (b.comp b)
  have q := ((s.pair (const_computes (0:ℕ).bits)).comp natEq_computes).cond
    (const_computes (BinaryRational.encode 0)) (((z.comp b).pair j).comp distCellProgram)
  have h := (q.pair ((d.pair b).comp petalWeightProgram)).comp BinaryRational.divWords_computes
  unfold shootQuot
  simpa only [Function.comp_def] using h

theorem shoot_quot (m i s : ℕ) (xs point : List ℚ) (p : ℕ × ℕ) :
    let z := pairBits (siftContext m (stretchRows xs),RationalArray.encode point)
    shootQuot (pairBits (pairBits (z,pairBits (i.bits,s.bits)),siftEdge p)) =
      BinaryRational.encode (shootPart m i s point xs p) := by
  intro z
  have e : extractPrefix (siftContext m (stretchRows xs)) = m.bits := extractPrefix_pairBits _ _
  have f : extractPrefix (siftEdge p) = p.1.bits := extractPrefix_pairBits _ _
  have g : discardPrefix (siftEdge p) = p.2.bits := discardPrefix_pairBits _ _
  simp only [shootQuot,z,extractPrefix_pairBits,discardPrefix_pairBits,e,f,g,petal_weight,natEq,
    value_bits,decide_eq_true_eq,shootPart,shootRead,petalAt,shootAddress]
  split <;> simp only [dist_cell,BinaryRational.divWords_pair]

def shootContext (m K : ℕ) (xs point : List ℚ) (tags : List ℕ) (es : List (ℕ × ℕ)) :=
  pairBits (pairBits (siftContext m (stretchRows xs),RationalArray.encode point),
    pairBits (addrWords tags,pairBits (K.bits,siftEdges es)))

noncomputable def shootSingle (x : Tape) :=
  let v := extractPrefix x
  let i := discardPrefix x
  let z := extractPrefix v
  let t := discardPrefix v
  let s := WordList.Lookup.run (pairBits (i,extractPrefix t))
  let ctx := pairBits (z,pairBits (i,s))
  let d := discardPrefix t
  let terms := WordList.mapWith shootQuot (pairBits (ctx,discardPrefix d))
  let a := distCell (pairBits (discardPrefix z,i))
  let sum := BinaryRational.addWords (pairBits (a,petalTotal terms))
  BinaryRational.divWords (pairBits (sum,BinaryRational.natWords (extractPrefix d)))

noncomputable def shootSingleProgram : PolyComputes shootSingle := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := a.comp a
  have t := a.comp b
  have s := (b.pair (t.comp a)).comp WordList.Lookup.run_computes
  have ctx := z.pair (b.pair s)
  have d := t.comp b
  have terms := (ctx.pair (d.comp b)).comp (WordList.mapWith_computes shootQuotProgram)
  have q := ((z.comp b).pair b).comp distCellProgram
  have sum := (q.pair (terms.comp petalTotalProgram)).comp BinaryRational.addWords_computes
  have out := (sum.pair ((d.comp a).comp BinaryRational.natWords_computes)).comp
    BinaryRational.divWords_computes
  unfold shootSingle
  simpa only [Function.comp_def] using out

theorem shoot_single (m K : ℕ) (xs point : List ℚ) (tags : List ℕ) (es : List (ℕ × ℕ)) (i : ℕ) :
    shootSingle (pairBits (shootContext m K xs point tags es,i.bits)) =
      BinaryRational.encode ((petalAt point i +
        (es.map (shootPart m i (tags[i]?.getD 0) point xs)).sum) / (K : ℚ)) := by
  simp only [shootSingle,shootContext,extractPrefix_pairBits,discardPrefix_pairBits,graft_lookup,
    siftEdges,WordList.mapWith_encode,List.map_map,Function.comp_def,shoot_quot,dist_cell]
  have e := petal_total (es.map (shootPart m i (tags[i]?.getD 0) point xs))
  simp only [RationalArray.encode,List.map_map,Function.comp_def] at e
  simp only [e,BinaryRational.addWords_pair,
    BinaryRational.natWords_bits,BinaryRational.divWords_pair,petalAt]

def shootInput (bs : Tape) (r u K : ℕ) (point : List ℚ) :=
  pairBits (pairBits (flagWords bs,u.bits),
    pairBits (pairBits (trialList r,K.bits),RationalArray.encode point))

noncomputable def shootRun (x : Tape) :=
  let v := extractPrefix x
  let f := extractPrefix v
  let d := discardPrefix x
  let t := extractPrefix d
  let point := discardPrefix d
  let xs := vineBase (pairBits (f,point))
  let es := boughRun (pairBits (v,xs))
  let tags := shootMachine (pairBits (WordList.Count.run f,pairBits (extractPrefix t,point)))
  let z := pairBits (pairBits (WordList.lengthBits f,stretchRun xs),point)
  let ctx := pairBits (z,pairBits (tags,pairBits (discardPrefix t,es)))
  WordList.mapWith shootSingle (pairBits (ctx,WordList.Indices.run point))

noncomputable def shootRunProgram : PolyComputes shootRun := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have f := a.comp a
  have t := b.comp a
  have pt := b.comp b
  have xs := (f.pair pt).comp vineBaseProgram
  have es := (a.pair xs).comp boughRunProgram
  have tags := ((f.comp WordList.Count.run_computes).pair ((t.comp a).pair pt)).comp shootMachineProgram
  have z := ((f.comp WordList.lengthBits_computes).pair (xs.comp stretchProgram)).pair pt
  have ctx := z.pair (tags.pair ((t.comp b).pair es))
  have out := (ctx.pair (pt.comp WordList.Indices.run_computes)).comp
    (WordList.mapWith_computes shootSingleProgram)
  unfold shootRun
  simpa only [Function.comp_def] using out

theorem shoot_run (bs : Tape) (r u K : ℕ) (point : List ℚ) (hn : 0 < bs.length)
    (hp : point.length = (boxCols (List.finRange bs.length) r).length) :
    shootRun (shootInput bs r u K point) =
      RationalArray.encode (shootChild r u K bs point) := by
  let xs := shootBase bs.length point
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have count : (WordList.Count.run (flagWords bs)).length = bs.length := by
    rw [flagWords,WordList.Count.run_encode,List.length_replicate,List.length_map]
  have base : vineBase (pairBits (flagWords bs,RationalArray.encode point)) =
      RationalArray.encode xs := vine_base bs point
  have he : boughRun (pairBits (pairBits (flagWords bs,u.bits),RationalArray.encode xs)) =
      siftEdges (sprigEdges bs u xs) := by
    have e := bough_result bs u xs
    rw [siftInput,petal_wire] at e
    exact e
  have tags : shootMachine (pairBits (WordList.Count.run (flagWords bs),
      pairBits (trialList r,RationalArray.encode point))) = addrWords (shootTags bs.length r) := by
    unfold trialList
    rw [shoot_machine _ _ _ hn count (by rw [List.length_replicate]; exact hp),List.length_replicate]
  have ids : WordList.Indices.run (RationalArray.encode point) =
      WordList.encode ((List.range point.length).map Nat.bits) := by
    rw [RationalArray.encode,WordList.Indices.run_encode,List.length_map]
  simp only [shootRun,shootInput,extractPrefix_pairBits,discardPrefix_pairBits,base,he,tags,
    len,stretch_run,ids,WordList.mapWith_encode,List.map_map,Function.comp_def]
  change WordList.encode ((List.range point.length).map (fun i =>
    shootSingle (pairBits (shootContext bs.length K xs point (shootTags bs.length r)
      (sprigEdges bs u xs),i.bits)))) = _
  simp only [shoot_single,shootChild,shootUpdate,xs,RationalArray.encode,List.map_map,Function.comp_def]

theorem shoot_machine_child (r b : ℕ) (w : Query (Fin n)) (hw : Canopy r b w) (hn : 0 < n)
    (H : Finset (Fin n)) (u K : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs w).1
    let Q := (indexedPack vs get u (enumerate vs H)).1.1
    let F := (tapeTree vs get Q).1
    let v := (Mix.prepare vs w (fun a b => (get a b).1) F K).1
    let x := shootInput (packedMask H) r u K (List.ofFn (canopyChart r w))
    Nonempty (Turing.TM2OutputsInTime shootRunProgram.program.machine x
      (some (RationalArray.encode (List.ofFn (canopyChart r v))))
      (shootRunProgram.time.eval x.length)) := by
  intro vs get Q F v x
  have len : (packedMask H).length = n := by simp [packedMask]
  have e : shootRun x = RationalArray.encode (List.ofFn (canopyChart r v)) := by
    unfold x
    rw [shoot_run _ _ _ _ _ (by omega) (by rw [List.length_ofFn,len]),shoot_prepare r b w hw]
  rw [← e]
  exact ⟨shootRunProgram.outputs x⟩

#print axioms prefix_envelope_fold_aux
#print axioms prefix_envelope_sum_aux
#print axioms prefix_envelope
#print axioms shoot_wire
#print axioms shootOp
#print axioms shootOpProgram
#print axioms shoot_copy
#print axioms shoot_op
#print axioms shootLoop
#print axioms shootLoopProgram
#print axioms shoot_loop
#print axioms shootCut
#print axioms shootCutProgram
#print axioms shoot_cut
#print axioms shootExpand
#print axioms shootExpandProgram
#print axioms shoot_expand
#print axioms shootMachine
#print axioms shootMachineProgram
#print axioms shoot_machine
#print axioms shootAddress
#print axioms shootAddressProgram
#print axioms shootQuot
#print axioms shootQuotProgram
#print axioms shoot_quot
#print axioms shootContext
#print axioms shootSingle
#print axioms shootSingleProgram
#print axioms shoot_single
#print axioms shootInput
#print axioms shootRun
#print axioms shootRunProgram
#print axioms shoot_run
#print axioms shoot_machine_child
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
