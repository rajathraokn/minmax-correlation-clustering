import PFacet
import CorrelationClustering.AstraDeviceFlareRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History
open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 250000

def flareSelect (t : Tape) :=
  let v := extractPrefix t
  if decide (value (extractPrefix v) ≤ value (discardPrefix t)) then [] else discardPrefix v

noncomputable def flareSelectProgram : PolyComputes flareSelect := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  exact (NatOps.le (a.comp a) b).cond (const_computes []) (a.comp b)

noncomputable def flareGrow (t : Tape) :=
  let n := extractPrefix t
  let k := (vineSize (value (WordList.lengthBits n))).bits
  let js := WordList.Indices.run (siftProduct n)
  WordList.cons [] (WordList.flatMapWith flareSelect (pairBits (pairBits (k,discardPrefix t),js)))

noncomputable def flareGrowProgram : PolyComputes flareGrow := by
  have a := extractPrefix_computes
  have k := vineSizeProgram (a.comp WordList.lengthBits_computes)
  have js := (a.comp siftProductProgram).comp WordList.Indices.run_computes
  have run := ((k.pair discardPrefix_computes).pair js).comp
    (WordList.flatMapWith_computes flareSelectProgram)
  exact WordList.cons_computes (const_computes []) run

theorem flare_indices (n : ℕ) :
    WordList.Indices.run (siftProduct (trialList n)) = addrWords (List.range (n*n)) := by
  have aux (ws : List Tape) :
      siftProduct (WordList.encode ws) =
        WordList.encode (ws.flatMap fun w => ws.map fun u => pairBits (w,u)) := by
    rw [siftProduct,WordList.flatMapWith_encode _ _ _ (fun w => ws.map fun u => pairBits (w,u))]
    intro w _
    simp only [siftRow,extractPrefix_pairBits,discardPrefix_pairBits,WordList.mapWith_encode,id_eq]
  have len (ws : List Tape) :
      (ws.flatMap fun w => ws.map fun u => pairBits (w,u)).length = ws.length * ws.length := by
    have e : (ws.flatMap fun w => ws.map fun u => pairBits (w,u)) = (ws.product ws).map pairBits := by
      simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def]
    rw [e,List.length_map]
    exact List.length_product _ _
  rw [trialList,aux,WordList.Indices.run_encode,len,List.length_replicate,addrWords]

theorem flare_grow (n i : ℕ) :
    flareGrow (pairBits (trialList n,trialList (fernWidth n i))) =
      trialList (fernWidth n (i+1)) := by
  have len : WordList.lengthBits (trialList n) = n.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  rw [flareGrow,extractPrefix_pairBits,discardPrefix_pairBits,len,value_bits,flare_indices,
    addrWords,WordList.flatMapWith_encode _ _ _ (fun w =>
      if vineSize n ≤ value w then [] else List.replicate (fernWidth n i) ([] : Tape))]
  · rw [trialList,← flare_step,WordList.encode,List.flatMap_map]
    simp only [Function.comp_def,value_bits]
  · intro w _
    simp only [flareSelect,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,
      decide_eq_true_eq,trialList]
    split <;> rfl

def flareStage (n i : ℕ) (t : Tape) :=
  pairBits (trialList n,pairBits (trialList (fernWidth n i),
    pairBits (trialList (fernWidth n (i-1)),pairBits (trialList i,t))))

noncomputable def flareInit (book : Tape) :=
  let v := WordList.Count.run book
  let t := pairBits (book,(pairBits (v,[])).reverse)
  pairBits (WordList.repeatWords (pairBits (v,[])),pairBits (trialList 1,
    pairBits (trialList 1,pairBits ([],t))))

noncomputable def flareInitProgram : PolyComputes flareInit := by
  have v := WordList.Count.run_computes.pair (const_computes [])
  have t := id_computes.pair (v.comp reverse_computes)
  have one := const_computes (trialList 1)
  exact (v.comp WordList.repeatWords_computes).pair
    (one.pair (one.pair ((const_computes []).pair t)))

theorem flare_init (as : List FrontRow) :
    flareInit (facetBook as) =
      flareStage as.length 0 (pairBits (facetBook as,relaySuffix as.length)) := by
  have e : WordList.Count.run (facetBook as) = List.replicate as.length true := by
    rw [facetBook,WordList.Count.run_encode,List.length_map]
  rw [flareInit,e,WordList.repeatWords_pair,List.length_replicate]
  rfl

noncomputable def flareExpand (t : Tape) :=
  let v := extractPrefix t
  let x := discardPrefix t
  let w := extractPrefix x
  let y := discardPrefix (discardPrefix x)
  pairBits (v,pairBits (flareGrow (pairBits (v,w)),
    pairBits (w,pairBits (WordList.cons [] (extractPrefix y),discardPrefix y))))

noncomputable def flareExpandProgram : PolyComputes flareExpand := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have w := b.comp a
  have y := (b.comp b).comp b
  have d := WordList.cons_computes (const_computes []) (y.comp a)
  exact a.pair (((a.pair w).comp flareGrowProgram).pair (w.pair (d.pair (y.comp b))))

theorem flare_expand (n i : ℕ) (t : Tape) :
    flareExpand (flareStage n i t) = flareStage n (i+1) t := by
  have inc : WordList.cons [] (trialList i) = trialList (i+1) := by
    rw [trialList,trialList,List.replicate_succ,WordList.encode]
  simp only [flareExpand,flareStage,extractPrefix_pairBits,discardPrefix_pairBits,flare_grow,
    inc,Nat.add_sub_cancel]

theorem flare_size (n i : ℕ) (t : Tape) :
    (flareStage n i t).length =
      4*n + 4*fernWidth n i + 4*fernWidth n (i-1) + 3 + (4*i + 1 + t.length) := by
  simp only [flareStage,pairBits_length,trial_size]
  omega

def flareTail (as : List FrontRow) := pairBits (facetBook as,relaySuffix as.length)

theorem flare_book {n : ℕ} (pos neg : Fin n → Finset (Fin n)) :
    (facetBook (frontGraph pos neg)).length ≤ n*(2*(3*(n*(2*n+2))+1)+2) := by
  have slots (xs : List ℕ) (le : xs.length ≤ n) (lt : ∀ i ∈ xs, i < n) :
      (addrWords xs).length ≤ n*(2*n+2) := by
    have s := WordList.encode_le_bound (xs.map Nat.bits) n (by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      exact (WordList.Indices.bits_length_le i).trans (lt i hi).le)
    rw [List.length_map] at s
    exact s.trans (Nat.mul_le_mul_right _ le)
  obtain ⟨len,bounds⟩ := front_size pos neg
  unfold facetBook
  apply le_trans (WordList.encode_le_bound _ (3*(n*(2*n+2))+1) ?_)
  · rw [List.length_map,len]
  intro w hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
  obtain ⟨⟨lp,bp⟩,⟨lm,bm⟩⟩ := bounds a ha
  have l := slots a.1 lp bp
  have m := slots a.2 lm bm
  rw [pairBits_length]
  dsimp only
  omega

theorem flare_room {n : ℕ} (pos neg : Fin n → Finset (Fin n)) (r : ℕ) :
    4*r+1+(flareTail (frontGraph pos neg)).length ≤ clockCap n r := by
  let z := (n+524288)^clockStages r
  have hn : n + 524288 ≤ z := Nat.le_self_pow (by unfold clockStages; omega) _
  have hr : r < z :=
    (Nat.lt_two_pow_self : r < 2^r).trans_le ((Nat.pow_le_pow_left (by omega : 2 ≤ n+524288) r).trans
      (Nat.pow_le_pow_right (by omega) (by unfold clockStages; omega)))
  have cmp (i : ℕ) (h : i ≤ 14) : n^i ≤ z^14 :=
    (Nat.pow_le_pow_left (by omega : n ≤ z) i).trans (Nat.pow_le_pow_right (by omega) h)
  have rz : z ≤ z^14 := Nat.le_self_pow (by decide) _
  have bound : 4*r+1+(2*(n*(2*(3*(n*(2*n+2))+1)+2))+1+(2*n+1)) ≤ 678*z^14 := by
    have c := cmp 3 (by decide)
    have d := cmp 2 (by decide)
    ring_nf
    omega
  have l : (relaySuffix n).length = 2*n+1 := by
    rw [relaySuffix,List.length_reverse,state_pair,clockBase,List.length_replicate,List.length_nil]
  simp only [flareTail,pairBits_length,(front_size pos neg).1,l]
  have book := flare_book pos neg
  change _ ≤ 678*z^14
  omega

noncomputable def flareMachine : ℕ → BitMachine.Program
  | 0 => flareInitProgram.program
  | i+1 => Composition.program (flareMachine i) flareExpandProgram.program

noncomputable def flareTime := flareInitProgram.time + flareExpandProgram.time

theorem flare_lift {f : Tape → Tape} (p : PolyComputes f) (x y : Tape)
    (out : f x = y) (m : ℕ) (len : x.length ≤ m)
    (le : p.time.eval m ≤ flareTime.eval m) :
    Nonempty (Turing.TM2OutputsInTime p.program.machine x (some y) (flareTime.eval m)) := by
  subst y
  have h := p.outputs x
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans ((polynomial_monotone p.time len).trans le)⟩⟩

theorem flare_chain {n : ℕ} (pos neg : Fin n → Finset (Fin n)) (r i : ℕ) (hi : i ≤ r) :
    let as := frontGraph pos neg
    Nonempty (Turing.TM2OutputsInTime (flareMachine i).machine (facetBook as)
      (some (flareStage n i (flareTail as))) ((i+1)*flareTime.eval (2*clockCap n r))) := by
  intro as
  have room : 4*r+1+(flareTail as).length ≤ clockCap n r := flare_room pos neg r
  induction i with
  | zero =>
    rw [flareMachine,Nat.zero_add,one_mul]
    have eq : flareInit (facetBook as) = flareStage n 0 (flareTail as) := by
      rw [flare_init]
      change flareStage as.length 0 (flareTail as) = _
      rw [show as.length = n from (front_size pos neg).1]
    apply flare_lift flareInitProgram _ _ eq
    · rw [flareTail,pairBits_length] at room
      dsimp only at room
      omega
    · rw [flareTime,Polynomial.eval_add]
      exact Nat.le_add_right _ _
  | succ i ih =>
    obtain ⟨prior⟩ := ih (by omega)
    have len : (flareStage n i (flareTail as)).length ≤ 2*clockCap n r := by
      have l := (flare_cap n r i (by omega)).1
      rw [flare_size]
      omega
    obtain ⟨step⟩ := flare_lift flareExpandProgram _ _ (flare_expand n i (flareTail as)) _ len (by
      rw [flareTime,Polynomial.eval_add]
      exact Nat.le_add_left _ _)
    rw [flareMachine,Nat.succ_mul (i+1),Nat.add_comm ((i+1)*flareTime.eval (2*clockCap n r))]
    exact ⟨Composition.outputs (flareMachine i) flareExpandProgram.program prior step⟩

def flareInput {n : ℕ} (G : SignedGraph (Fin n)) := facetBook (frontGraph G.pos G.neg)

def flareOutput {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :=
  flareStage n r (pairBits (flareInput G,relaySuffix n))

theorem flare_machine {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    Nonempty (Turing.TM2OutputsInTime (flareMachine r).machine (flareInput G)
      (some (flareOutput G r)) ((flarePrice flareTime).eval (clockCap n r))) := by
  obtain ⟨h⟩ := flare_chain G.pos G.neg r r le_rfl
  rw [flareTail,(front_size G.pos G.neg).1] at h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans (flare_charge flareTime n r)⟩⟩

theorem flare_front {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) (lp : BitMachine.Program)
    (S : Polynomial ℕ) (h : RelayFront lp S G r (flareOutput G r)) :
    RelayFront (Composition.program (flareMachine r) lp) (S + flarePrice flareTime)
      G r (flareInput G) := by
  obtain ⟨out,ok,⟨last⟩⟩ := h
  obtain ⟨first⟩ := flare_machine G r
  refine ⟨out,ok,?_⟩
  rw [Polynomial.eval_add]
  exact ⟨Composition.outputs (flareMachine r) lp first last⟩

#print axioms flareSelect
#print axioms flareSelectProgram
#print axioms flareGrow
#print axioms flareGrowProgram
#print axioms flare_indices
#print axioms flare_grow
#print axioms flareStage
#print axioms flareInit
#print axioms flareInitProgram
#print axioms flare_init
#print axioms flareExpand
#print axioms flareExpandProgram
#print axioms flare_expand
#print axioms flare_size
#print axioms flareTail
#print axioms flare_book
#print axioms flare_room
#print axioms flareMachine
#print axioms flareTime
#print axioms flare_lift
#print axioms flare_chain
#print axioms flareInput
#print axioms flareOutput
#print axioms flare_machine
#print axioms flare_front
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
