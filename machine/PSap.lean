import PShoot
import CorrelationClustering.AstraDeviceSapRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000

def sapTape (r : ℕ) (a : Sap n) : Tape :=
  let point := sapData r a.src
  match a.via with
  | none => false :: RationalArray.encode point
  | some (H,u,l) => true :: shootInput (packedMask H) r u l point

def sapResult (r : ℕ) (a : Sap n) := RationalArray.encode (sapData r a.dst)

def sapMux (f : Tape → Tape) (x : Tape) :=
  if x.head?.getD false then f x.tail else x.tail

noncomputable def sapMuxProgram {f : Tape → Tape} (p : PolyComputes f) : PolyComputes (sapMux f) := by
  have t := WordOperations.tail_computes
  have h := BitMachine.head_computes.cond (t.comp p) t
  simpa only [sapMux,Function.comp_def] using h

noncomputable def sapMove := sapMux shootRun

noncomputable def sapProgram : PolyComputes sapMove := sapMuxProgram shootRunProgram

theorem sap_size (r : ℕ) (a : Sap n) :
    (sapTape r a).length = sapInputSize r a ∧ (sapResult r a).length = sapWire r a.dst := by
  constructor
  · unfold sapTape sapInputSize sapWire
    cases a.via with
    | none => simp [petal_wire]
    | some z =>
      obtain ⟨H,u,l⟩ := z
      have h : (packedMask H).length = n := by simp [packedMask]
      simp only [shootInput,List.length_cons,pairBits_length,spool_mask,h,trial_size,
        Nat.size_eq_bits_len,petal_wire]
      omega
  · rw [sapResult,sapWire,petal_wire]

theorem sap_move (r : ℕ) (a : Sap n) (hn : 0 < n) (ok : SapOK r a) :
    sapMove (sapTape r a) = sapResult r a := by
  have h := ok.2.2
  unfold sapTape sapResult
  cases e : a.via with
  | none =>
    rw [e] at h
    change a.dst = a.src at h
    rw [h]
    rfl
  | some z =>
    obtain ⟨H,u,l⟩ := z
    rw [e] at h
    obtain ⟨_,_,eq⟩ := h
    have len : (packedMask H).length = n := by simp [packedMask]
    change shootRun (shootInput (packedMask H) r u l (sapData r a.src)) = _
    rw [shoot_run _ _ _ _ _ (by omega) (by rw [sapData,List.length_ofFn,len]),eq]

def SapRunTime (r : ℕ) (a : Sap n) (bill : ℕ) : Prop :=
  ∃ ticks : ℕ, (sapTape r a).length + ticks + (sapResult r a).length = bill ∧
    Nonempty (Turing.TM2OutputsInTime sapProgram.program.machine
      (sapTape r a) (some (sapResult r a)) ticks)

theorem sap_machine (G : SignedGraph (Fin n)) (r : ℕ) (a : Sap n) (ha : a ∈ sapRun G r) :
    SapRunTime r a (sapBill sapProgram.time r a) := by
  refine ⟨sapProgram.time.eval (sapTape r a).length,?_,?_⟩
  · rw [(sap_size r a).1,(sap_size r a).2,sapBill]
  · rw [← sap_move r a (sap_pos G r ha) ((sap_run G r).2 a ha)]
    exact ⟨sapProgram.outputs _⟩

def sapFeed (r B : ℕ) (a : Sap n) :=
  UnitBox.wirePair (UnitBox.wirePair B.bits (true :: sapResult r a)) []

def SapConsume (r : ℕ) (a : Sap n) (t : NodeTask) : Prop :=
  ∃ S B K Z ticks, t = nodeTask a.dst S B r K Z ∧ B ≤ n ∧ K ≤ n+Z ∧
    let x := bloomInput (packedMask S) K Z (sapFeed r B a)
    x.length + ticks ≤ canopyPrice canopyPoly n r t ∧
    Nonempty (Turing.TM2OutputsInTime (preparedMachine bloomProgram) x (some t.y) ticks)

theorem sap_consume (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r)
    (a : Sap n) (ha : a ∈ sapRun G r) (t : NodeTask) (ht : t ∈ runTasks G r)
    (link : SapLink r a t) : SapConsume r a t := by
  obtain ⟨len,q,i,hi,run⟩ := ((forest_run G r).2 t ht).1
  obtain ⟨S,B,K,Z,eq,hb,hk⟩ := link
  have hw := ((sap_run G r).2 a ha).2.1
  let x := canopyChart r a.dst
  let fee := fun c => (a.dst c).2
  have e : t = nodeTask (slotQuery r x fee) S B r K Z := by
    rw [canopy_chart r _ a.dst hw,eq]
  have ok : CanopyPoint n r x := fun _ => (hw _).1
  let input := bloomInput (packedMask S) K Z (sapFeed r B a)
  have feed : sapFeed r B a = UnitBox.wirePair (UnitBox.pointWord B x) [] := by
    rw [sapFeed,sapResult,sapData,UnitBox.pointWord,petal_wire]
  have prep : bloomRun input = nodeWord t := by
    unfold input
    rw [e,feed]
    exact bloom_node r x fee hr S B K Z hb []
  have size : input.length ≤ canopyRoom n r t := by
    rw [e] at len ⊢
    unfold input
    rw [bloom_size,feed]
    exact canopy_budget r x fee S B K Z hb ok len
  rw [← prep] at run
  let ticks := 93217639*t.D + bloomProgram.time.eval (canopyRoom n r t)
  refine ⟨S,B,K,Z,ticks,eq,hb,hk,?_,after_word bloomProgram run hi size⟩
  change input.length + ticks ≤ _
  rw [canopyPrice,canopyPoly,Polynomial.eval_add,Polynomial.eval_X]
  unfold ticks
  omega

theorem sap_consume_all (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) :
    ∃ sub : List (Sap n), sub.Sublist (sapRun G r) ∧ List.Forall₂ (SapConsume r) sub (runTasks G r) := by
  have aux {ts : List (Sap n)} {jobs : List NodeTask}
      (h : List.Forall₂ (SapLink r) ts jobs) (u : ts ⊆ sapRun G r) (v : jobs ⊆ runTasks G r) :
      List.Forall₂ (SapConsume r) ts jobs := by
    induction h with
    | nil => exact .nil
    | cons h _ ih =>
      exact .cons (sap_consume G r hr _ (u List.mem_cons_self) _ (v List.mem_cons_self) h)
        (ih (fun _ hx => u (List.mem_cons_of_mem _ hx)) (fun _ hx => v (List.mem_cons_of_mem _ hx)))
  obtain ⟨ts,h,l⟩ := sap_cover G r
  exact ⟨ts,h,aux l h.subset (fun _ hx => hx)⟩

theorem sap_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂ (SapRunTime r) (sapRun G r) costs ∧
    ∃ sub : List (Sap n), sub.Sublist (sapRun G r) ∧ List.Forall₂ (SapConsume r) sub (runTasks G r) ∧
    (2 ≤ n → ((zTotal G r + costs.sum + canopyCost canopyPoly G r : ℕ) : ℝ) ≤
      (9 + (sapConstant sapProgram.time canopyPoly : ℝ)) *
        ((n : ℝ)^(1600720/δ))^(sapDegree sapProgram.time canopyPoly)) := by
  intro δ r a
  obtain ⟨len,eq,bound,steps⟩ := sap_rate sapProgram.time canopyPoly G ε he q
  have hr : 0 < r := Nat.ceil_pos.mpr (div_pos (by norm_num) (lt_min he zero_lt_one))
  obtain ⟨sub,inc,rel⟩ := sap_consume_all G r hr
  refine ⟨len,eq,bound,(sapRun G r).map (sapBill sapProgram.time r),?_,sub,inc,rel,steps⟩
  have aux (ts : List (Sap n)) (h : ∀ t ∈ ts, t ∈ sapRun G r) :
      List.Forall₂ (SapRunTime r) ts (ts.map (sapBill sapProgram.time r)) := by
    induction ts with
    | nil => exact .nil
    | cons t ts ih =>
      exact .cons (sap_machine G r t (h _ List.mem_cons_self))
        (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
  exact aux _ (fun _ h => h)

#print axioms sapTape
#print axioms sapResult
#print axioms sapMux
#print axioms sapMuxProgram
#print axioms sapMove
#print axioms sapProgram
#print axioms sap_size
#print axioms sap_move
#print axioms SapRunTime
#print axioms sap_machine
#print axioms sapFeed
#print axioms SapConsume
#print axioms sap_consume
#print axioms sap_consume_all
#print axioms sap_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
