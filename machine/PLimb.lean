import PTrunk
import CorrelationClustering.AstraDeviceLimbNode

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

def limbInput (k Z B : ℕ) (bs : Tape) (qs ys : List ℚ) :=
  pairBits (pairBits (trialList k,pairBits (trialList (heavyZ k Z),B.bits)),
    pairBits (pairBits (pairBits (flagWords bs,(128*Z).bits),UnitBox.wireRow qs),UnitBox.wireRow ys))

noncomputable def limbProbe (x : Tape) :=
  trunkRun (pairBits (extractPrefix x,stretchRun (discardPrefix x)))

noncomputable def limbProbeProgram : PolyComputes limbProbe := by
  have p := (extractPrefix_computes.pair (discardPrefix_computes.comp stretchProgram)).comp trunkProgram
  simpa only [limbProbe,Function.comp_def] using p

theorem limb_probe (u : ℕ) (bs : Tape) (qs : List ℚ) :
    limbProbe (pairBits (pairBits (flagWords bs,u.bits),UnitBox.wireRow qs)) =
      (limbCount u bs qs).bits := by
  have e : UnitBox.wireRow qs = RationalArray.encode qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      rw [UnitBox.wireRow,ih]
      rfl
  rw [limbProbe,extractPrefix_pairBits,discardPrefix_pairBits,e,stretch_run]
  exact trunk_run bs u (stretchRows qs)

noncomputable def limbRun (x : Tape) :=
  let v := extractPrefix x
  let k := extractPrefix v
  let t := discardPrefix v
  let scale := extractPrefix t
  let d := discardPrefix x
  let a := extractPrefix d
  let m := limbProbe a
  let bs := extractPrefix (extractPrefix a)
  let K := WordList.lengthBits k
  let L := (524288*value K*value (WordList.lengthBits scale)).bits
  let data := pairBits (K,pairBits (m,pairBits (scale,pairBits (bs,discardPrefix d))))
  if 2 ≤ value m then shellRun (pairBits (pairBits (k,pairBits (L,discardPrefix t)),data)) else []

noncomputable def limbProgram : PolyComputes limbRun := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have k := a.comp a
  have t := a.comp b
  have s := t.comp a
  have v := b.comp a
  have m := v.comp limbProbeProgram
  have bs := (v.comp a).comp a
  have K := k.comp WordList.lengthBits_computes
  have L := NatOps.mul (NatOps.mul (const_computes (524288 : ℕ).bits) K) (s.comp WordList.lengthBits_computes)
  have f := K.pair (m.pair (s.pair (bs.pair (b.comp b))))
  have job := ((k.pair (L.pair (t.comp b))).pair f).comp shellProgram
  have p := (NatOps.le (const_computes (2 : ℕ).bits) m).cond job (const_computes [])
  simpa only [limbRun,Function.comp_def,decide_eq_true_eq,value_bits] using p

theorem limb_length (k Z B c : ℕ) (bs : Tape) (qs ys : List ℚ)
    (hk : k ≤ c) (hz : Z ≤ c) (hb : B ≤ c) (hn : bs.length ≤ c)
    (hq : (UnitBox.wireRow qs).length ≤ c) (hy : (UnitBox.wireRow ys).length ≤ c) :
    (limbInput k Z B bs qs ys).length ≤ 8*c^3 + 640*c + 32 := by
  have b := (WordList.Indices.bits_length_le B).trans hb
  have z := (WordList.Indices.bits_length_le (128*Z)).trans (Nat.mul_le_mul_left 128 hz)
  have s : heavyZ k Z ≤ c^3 := by
    rw [heavyZ,show c^3 = c^2*c by ring]
    gcongr
  simp only [limbInput,pairBits_length,spool_mask,trial_size]
  omega

theorem limb_run (k Z B : ℕ) (H : Finset (Fin n)) (qs ys : List ℚ)
    (h : 1 < limbCount (128*Z) (packedMask H) qs → ∃ src : Query (Fin n), ys = denseRows src) :
    limbRun (limbInput k Z B (packedMask H) qs ys) = limbRecord k Z B (packedMask H) qs ys := by
  have e (i : ℕ) : WordList.lengthBits (trialList i) = i.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  simp only [limbRun,limbInput,discardPrefix_pairBits,extractPrefix_pairBits,limb_probe,
    value_bits,e,limbRecord]
  by_cases b : 1 < limbCount (128*Z) (packedMask H) qs
  · rw [if_pos (show 2 ≤ limbCount (128*Z) (packedMask H) qs from b),if_pos b]
    obtain ⟨src,rfl⟩ := h b
    exact shell_run src H k _ _ _ _
  · rw [if_neg (show ¬ 2 ≤ limbCount (128*Z) (packedMask H) qs from b),if_neg b]

theorem limb_machine (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask read S B r K Z
    let jobs := (UnitBox.wireSplit a.v).2
    ∃ (H : Finset (Fin n)) (ys : List ℚ),
      limbRun (limbInput a.k a.Z (min B n) (packedMask H) a.qs ys) = jobs ∧
      (UnitBox.wireRow ys).length ≤ jobs.length := by
  intro a jobs
  obtain ⟨H,ys,eq,b,h⟩ := limb_node read S B r K Z
  exact ⟨H,ys,(limb_run _ _ _ H _ _ h).trans eq,b⟩

abbrev LimbArgs := ℕ × ℕ × ℕ × ℕ × Tape × List ℚ

def limbRequest (a : NodeTask) (i : LimbArgs) :=
  pairBits (limbInput a.k a.Z i.2.2.2.1 i.2.2.2.2.1 a.qs i.2.2.2.2.2,
    pairBits (sproutContext a i.1 i.2.1,i.2.2.1.bits))

noncomputable def limbJoin (x : Tape) :=
  let v := discardPrefix x
  pairBits (extractPrefix v,pairBits (discardPrefix v,limbRun (extractPrefix x)))

noncomputable def limbJoinProgram : PolyComputes limbJoin := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have h := (b.comp a).pair ((b.comp b).pair (a.comp limbProgram))
  simpa only [limbJoin,Function.comp_def] using h

noncomputable def limbCap : Polynomial ℕ :=
  2*(8*Polynomial.X^3+640*Polynomial.X+32)+1+sproutCap

def limbValid (a : NodeTask) (i : LimbArgs) :=
  limbJoin (limbRequest a i) =
    cullRequest a (i.1,i.2.1,i.2.2.1,(UnitBox.wireSplit a.v).2) ∧
  sproutValid a (cullData a i.1 i.2.1 i.2.2.1 (UnitBox.wireSplit a.v).2)

theorem limb_supply (G : SignedGraph (Fin n)) (r : ℕ) (a : NodeTask) (ha : a ∈ runTasks G r)
    (L B M : ℕ) (jobs : Tape) (ok : sproutValid a (cullData a L B M jobs)) :
    ∃ i, limbValid a i ∧ limbJoin (limbRequest a i) = cullRequest a (L,B,M,jobs) ∧
      (limbRequest a i).length ≤ limbCap.eval (nodeCap a) := by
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
  have aux : ∃ (H : Finset (Fin n)) (ys : List ℚ),
      limbRun (limbInput a.k a.Z (min D n) (packedMask H) a.qs ys) = jobs ∧
      (UnitBox.wireRow ys).length ≤ jobs.length := by
    rw [← ej,ea]
    exact limb_machine w S D r K Z
  obtain ⟨H,ys,eq,b⟩ := aux
  let i : LimbArgs := (L,B,M,min D n,packedMask H,ys)
  have e : limbJoin (limbRequest a i) = cullRequest a (L,B,M,jobs) := by
    simp only [limbJoin,limbRequest,i,extractPrefix_pairBits,discardPrefix_pairBits,eq,cullRequest]
  refine ⟨i,?_,e,?_⟩
  · rw [limbValid,ej]
    exact ⟨e,ok⟩
  · have hm : (packedMask H).length ≤ nodeCap a := by simpa [packedMask] using hn
    have r := limb_length _ _ _ _ _ _ _ hk z ((min_le_right D n).trans hn) hm q (b.trans j)
    simp only [limbRequest,i,cullRequest,pairBits_length,limbCap,Polynomial.eval_mul,
      Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_X,
      Polynomial.eval_one] at len ⊢
    omega

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def limbBatchProgram :
    PolyComputes (((((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) ∘ sproutMake) ∘ cullMake) ∘ limbJoin) :=
  limbJoinProgram.comp cullBatchProgram

theorem limb_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := limbBatchProgram.time.comp limbCap
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂
      (preparedCost limbBatchProgram limbValid limbRequest)
      (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  apply prepared_rate limbBatchProgram limbCap limbValid limbRequest G ε he q
  intro r a ha
  obtain ⟨L,B,M,jobs,ok,read,S,ds,hq,hb,hm⟩ := cull_actual G r a ha
  have h := repack_run G r a ha
  obtain ⟨i,vi,eq,len⟩ := limb_supply G r a ha L B M jobs ok
  refine ⟨i,vi,?_,len⟩
  rw [Function.comp_apply,eq,Function.comp_apply,cull_make a _ read S hq hb,Function.comp_apply,
    sprout_make a (cullFields a (L,B,M,jobs)) ok read S ds hq hb hm]
  exact weave_word a L (sproutList a (cullData a L B M jobs)) h ok.2.2.2.2

#print axioms limbInput
#print axioms limbProbe
#print axioms limbProbeProgram
#print axioms limb_probe
#print axioms limbRun
#print axioms limbProgram
#print axioms limb_length
#print axioms limb_run
#print axioms limb_machine
#print axioms limbRequest
#print axioms limbJoin
#print axioms limbJoinProgram
#print axioms limbCap
#print axioms limbValid
#print axioms limb_supply
#print axioms limbBatchProgram
#print axioms limb_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
