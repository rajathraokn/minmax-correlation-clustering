import PSap
import CorrelationClustering.AstraDeviceArborRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000

def arborCmd (r : ℕ) : ArborOp n → Tape
  | none => []
  | some none => [true,false]
  | some (some (H,u,l)) => true :: true :: shootInput (packedMask H) r u l []

def arborVal (r : ℕ) (w : Query (Fin n)) := RationalArray.encode (sapData r w)

theorem arbor_cmd (r : ℕ) (a : Sap n) :
    (arborCmd r (some a.via)).head?.getD false = true ∧
    (arborCmd r (some a.via)).tail ++ arborVal r a.src = sapTape r a := by
  unfold sapTape
  cases a.via with
  | none => exact ⟨rfl,rfl⟩
  | some z =>
    obtain ⟨H,u,l⟩ := z
    simp [arborCmd,arborVal,shootInput,pairBits,List.append_assoc]
    rfl

theorem arbor_bits (r : ℕ) (e : ArborOp n) : (arborCmd r e).length = arborBits r e := by
  rcases e with _ | (_ | ⟨H,u,l⟩)
  · rfl
  · rfl
  · have h : (packedMask H).length = n := by simp [packedMask]
    simp only [arborCmd,arborBits,shootInput,List.length_cons,pairBits_length,spool_mask,h,trial_size,
      Nat.size_eq_bits_len,RationalArray.encode,List.map_nil,WordList.encode,List.length_nil]
    omega

def arborState (st log : List Tape) := pairBits (WordList.encode st,WordList.encode log)

def arborOp (f : Tape → Tape) (x : Tape) :=
  let v := discardPrefix x
  let e := extractPrefix v
  let a := discardPrefix v
  let st := extractPrefix a
  let log := discardPrefix a
  let y := f (e.tail ++ WordList.head st)
  if e.head?.getD false then pairBits (WordList.cons y st,WordList.cons y log)
  else pairBits (WordList.tail st,log)

noncomputable def arborOpProgram {f : Tape → Tape} (p : PolyComputes f) : PolyComputes (arborOp f) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have e := b.comp a
  have acc := b.comp b
  have st := acc.comp a
  have log := acc.comp b
  have y := ((e.comp WordOperations.tail_computes).append (st.comp WordList.head_computes)).comp p
  have push := (WordList.cons_computes y st).pair (WordList.cons_computes y log)
  have pop := (st.comp WordList.tail_computes).pair log
  have h := (e.comp BitMachine.head_computes).cond push pop
  simpa only [arborOp,Function.comp_def] using h

noncomputable def arborStep (r : ℕ) (a : Tape) (e : ArborOp n) :=
  WordList.Fold.operation (arborOp sapMove) [] a (arborCmd r e)

theorem arbor_push (r m : ℕ) (hn : 2 ≤ n) (len : (boxCols (List.finRange n) r).length ≤ m)
    (a : Sap n) (ok : SapOK r a) (st log : List Tape) :
    ArborSpan (arborStep (n := n) r) (6*arborLimit m+6)
      (arborState (arborVal r a.src::st) log) [some a.via]
      (arborState (arborVal r a.dst::arborVal r a.src::st) (arborVal r a.dst::log)) := by
  apply arbor_single
  · obtain ⟨h,g⟩ := arbor_cmd r a
    simp only [arborStep,WordList.Fold.operation,arborOp,arborState,discardPrefix_pairBits,
      extractPrefix_pairBits,WordList.encode,WordList.head_cons,h,if_true,g,
      sap_move r a (by omega) ok]
    rfl
  · have le : (arborVal r a.dst).length ≤ arborLimit m := by
      rw [arborVal,sapData,← petal_wire]
      exact (canopy_wire r (canopyChart r a.dst) (fun _ => (ok.2.1 _).1)).trans
        (arbor_cap r hn len)
    simp only [arborState,pairBits_length,WordList.encode,WordList.length_cons]
    omega

theorem arbor_pop (r m : ℕ) (v : Tape) (st log : List Tape) :
    ArborSpan (arborStep (n := n) r) (6*arborLimit m+6)
      (arborState (v::st) log) [none] (arborState st log) := by
  apply arbor_single
  · simp only [arborStep,WordList.Fold.operation,arborOp,arborState,discardPrefix_pairBits,
      extractPrefix_pairBits,WordList.encode,arborCmd,List.head?_nil,Option.getD_none,
      Bool.false_eq_true,if_false,WordList.tail_cons]
  · simp only [arborState,pairBits_length,WordList.encode,WordList.length_cons]
    omega

noncomputable def arborPoly : Polynomial ℕ :=
  let x := Polynomial.X
  x + x * (6 * (16 * (x^2 + 11)^3)^2 + 6)

def arborSeed (root : Tape) := arborState [root] []

def arborPack (root : Tape) (ws : List Tape) :=
  WordList.Fold.pack (WordList.encode ws) [] (arborSeed root)

theorem arbor_pack (root : Tape) (ws : List Tape) :
    (arborPack root ws).length = 2*(WordList.encode ws).length + (arborSeed root).length + 2 ∧
    root.length ≤ (arborPack root ws).length ∧ ws.length ≤ (arborPack root ws).length := by
  simp only [arborPack,WordList.Fold.length_pack,arborSeed,arborState,pairBits_length,
    WordList.encode,WordList.length_cons,List.length_nil,WordList.length_encode]
  omega

theorem arbor_loop (r : ℕ) (hn : 2 ≤ n) {w : Query (Fin n)} {ts es} (h : Arbor w ts es)
    (ok : ∀ a ∈ ts, SapOK r a) :
    let root := arborVal r w
    let x := arborPack root (es.map (arborCmd r))
    WordList.Fold.run (arborOp sapMove) arborPoly x =
      arborState [root] (ts.map (sapResult r)).reverse := by
  intro root x
  let ws := es.map (arborCmd r)
  let m := x.length
  have sizes := arbor_pack root ws
  have cnt : es.length ≤ m := by
    have g : ws.length ≤ m := sizes.2.2
    rwa [show ws.length = es.length from List.length_map _] at g
  have len : (boxCols (List.finRange n) r).length ≤ m := by
    apply le_trans _ sizes.2.1
    simp only [root,arborVal,sapData,RationalArray.encode,WordList.length_encode,List.length_map,
      List.length_ofFn]
    omega
  let C := 6*arborLimit m+6
  have trace := arbor_fold r C (arborStep r) (arborVal r) arborState (arbor_push r m hn len)
    (arbor_pop r m) h ok [] []
  have e := trace.1
  rw [List.append_nil] at e
  change WordList.Fold.run _ _ (WordList.Fold.pack (WordList.encode ws) [] (arborSeed root)) = _
  rw [WordList.Fold.run_encode _ _ _ _ _ ((arborSeed root).length + es.length*C)]
  · unfold ws
    rw [List.foldl_map]
    exact e
  · intro j
    unfold ws
    rw [← List.map_take,List.foldl_map]
    exact trace.2 j
  · have eq : arborPoly.eval m = m + m*C := by
      simp only [arborPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
        Polynomial.eval_X,Polynomial.eval_ofNat,C,arborLimit]
    change _ ≤ arborPoly.eval m
    rw [eq]
    have k : m = 2*(WordList.encode ws).length + (arborSeed root).length + 2 := sizes.1
    have le := Nat.mul_le_mul_right C cnt
    simp only [List.length_nil]
    omega

def arborInput (G : SignedGraph (Fin n)) (r : ℕ) :=
  let a := arborRun G r
  pairBits (arborVal r a.1,WordList.encode (a.2.map (arborCmd r)))

theorem arbor_length (G : SignedGraph (Fin n)) (r : ℕ) :
    (arborInput G r).length = arborInputSize G r := by
  simp only [arborInput,arborInputSize,arborVal,sapWire,petal_wire,pairBits_length,
    WordList.length_encode,List.length_map,List.map_map,Function.comp_def,arbor_bits]

noncomputable def arborBatch (x : Tape) :=
  let init := arborSeed (extractPrefix x)
  let pack := WordList.Fold.pack (discardPrefix x) [] init
  WordList.reverse (discardPrefix (WordList.Fold.run (arborOp sapMove) arborPoly pack))

noncomputable def arborProgram : PolyComputes arborBatch := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := const_computes []
  have seed := (WordList.cons_computes a z).pair z
  have pack := WordList.Fold.pack_computes b z seed
  have loop := WordList.Fold.run_computes (arborOpProgram sapProgram) arborPoly
  have out := ((pack.comp loop).comp b).comp WordList.reverse_computes
  simpa only [arborBatch,arborSeed,arborState,WordList.encode,Function.comp_def] using out

theorem arbor_batch (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    arborBatch (arborInput G r) = WordList.encode ((sapRun G r).map (sapResult r)) := by
  have e := arbor_loop r hn (arbor_run G r).1 (sap_run G r).2
  simp only [arborPack] at e
  rw [arborBatch,arborInput,extractPrefix_pairBits,discardPrefix_pairBits,e,arborState,
    discardPrefix_pairBits,WordList.reverse_encode,List.reverse_reverse]

noncomputable def arborTime := arborProgram.time + Polynomial.X

theorem arbor_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) (hn : 2 ≤ n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let x := arborInput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ sub : List (Sap n), sub.Sublist (sapRun G r) ∧ List.Forall₂ (SapConsume r) sub (runTasks G r) ∧
    ∃ ticks : ℕ, Nonempty (Turing.TM2OutputsInTime arborProgram.program.machine
      x (some (WordList.encode ((sapRun G r).map (sapResult r)))) ticks) ∧
    ((zTotal G r + (ticks + x.length) + canopyCost canopyPoly G r : ℕ) : ℝ) ≤
      (9 + (arborConstant arborTime canopyPoly : ℝ)) *
        ((n : ℝ)^(1600720/δ))^(arborDegree arborTime canopyPoly) := by
  intro δ r a x
  obtain ⟨len,eq,bound,steps⟩ := arbor_rate arborTime canopyPoly G ε he q
  have hr : 0 < r := Nat.ceil_pos.mpr (div_pos (by norm_num) (lt_min he zero_lt_one))
  obtain ⟨sub,inc,rel⟩ := sap_consume_all G r hr
  refine ⟨len,eq,bound,sub,inc,rel,arborProgram.time.eval x.length,?_,?_⟩
  · rw [← arbor_batch G r hn]
    exact ⟨arborProgram.outputs x⟩
  · have cost : arborProgram.time.eval x.length + x.length = arborTime.eval (arborInputSize G r) := by
      rw [arborTime,Polynomial.eval_add,Polynomial.eval_X,← arbor_length]
    rw [cost]
    exact steps hn

#print axioms arborCmd
#print axioms arborVal
#print axioms arbor_cmd
#print axioms arbor_bits
#print axioms arborState
#print axioms arborOp
#print axioms arborOpProgram
#print axioms arborStep
#print axioms arbor_push
#print axioms arbor_pop
#print axioms arborPoly
#print axioms arborSeed
#print axioms arborPack
#print axioms arbor_pack
#print axioms arbor_loop
#print axioms arborInput
#print axioms arbor_length
#print axioms arborBatch
#print axioms arborProgram
#print axioms arbor_batch
#print axioms arborTime
#print axioms arbor_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
