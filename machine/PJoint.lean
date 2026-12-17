import PControl
namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations

def tableProgram {Q : Type} [Fintype Q] (p : Table Q) (q : Q) : BitMachine.Program where
  K := Jack
  input := .three
  output := .four
  Label := Q
  main := q
  State := TMView
  initial := tmBlank
  code := tmCode p

noncomputable def afterWord {Q : Type} [Fintype Q] {f : Tape → Tape}
    (a : PolyComputes f) (p : Table Q) (q : Q) :=
  Composition.program a.program (tableProgram p q)

theorem after_word {Q : Type} [Fintype Q] {f : Tape → Tape}
    (a : PolyComputes f) {p : Table Q} {q r : Q} {x y : Tape} {i m n : ℕ}
    (h : Stops p (q,[],[],f x,[]) (r,[],[],[],y) i) (hi : i+1 ≤ m) (hx : x.length ≤ n) :
    Nonempty (Turing.TM2OutputsInTime (afterWord a p q).machine x (some y)
      (m+a.time.eval n)) := by
  obtain ⟨run⟩ := turing_table h hi
  have g := Composition.outputs a.program (tableProgram p q) (a.outputs x) run
  exact ⟨⟨g.toEvalsTo,g.steps_le_m.trans (Nat.add_le_add_left (poly_mono _ hx) _)⟩⟩

noncomputable def bundleRun (x : Tape) :=
  bundleWord (extractPrefix (discardPrefix x)) (discardPrefix (discardPrefix x))
    (denseRun (extractPrefix x))

noncomputable def bundleProgram : PolyComputes bundleRun := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have p := frameProgram (b.comp a) (frameProgram (b.comp b) (a.comp denseProgram))
  unfold bundleRun bundleWord
  simpa only [Function.comp_def] using p

theorem bundle_success (k K Z : ℕ) (bs : Tape) (qs : List ℚ) (t v : Tape) :
    bundleRun (bundleRequest t v (denseRequest k K Z bs qs)) =
      bundleWord t v (controllerWord k K Z bs (stretchRows qs)) := by
  change bundleRun (pairBits (denseRequest k K Z bs qs,pairBits (t,v))) = _
  simp only [bundleRun,discardPrefix_pairBits,extractPrefix_pairBits,dense_success]

theorem bundle_size (k K Z : ℕ) (bs : Tape) (qs : List ℚ) (t v : Tape) :
    (bundleRequest t v (denseRequest k K Z bs qs)).length ≤
      bundleCap t v (denseCap k K Z bs.length qs) := by
  have h : (denseRequest k K Z bs qs).length ≤ denseCap k K Z bs.length qs :=
    flags_size k K Z bs _
  change (pairBits (denseRequest k K Z bs qs,pairBits (t,v))).length ≤ _
  simp only [pairBits_length,bundleCap]
  omega

noncomputable def jointMachine {Q : Type} [Fintype Q] (p : Table Q) (q : Q) :=
  (afterWord bundleProgram p q).machine

theorem joint_steps {Q : Type} [Fintype Q] {p : Table Q} {q r : Q} {y : Tape} {i m : ℕ}
    (k K Z : ℕ) (bs : Tape) (qs : List ℚ) (t v : Tape)
    (h : Stops p (q,[],[],bundleWord t v (controllerWord k K Z bs (stretchRows qs)),[])
      (r,[],[],[],y) i) (hi : i+1 ≤ m) :
    Nonempty (Turing.TM2OutputsInTime (jointMachine p q)
      (bundleRequest t v (denseRequest k K Z bs qs)) (some y)
      (m+bundleProgram.time.eval (bundleCap t v (denseCap k K Z bs.length qs)))) := by
  rw [← bundle_success] at h
  exact after_word bundleProgram h hi (bundle_size k K Z bs qs t v)

def jointRequest (a : NodeTask) :=
  bundleRequest a.t a.v (denseRequest a.k a.K a.Z a.bs a.qs)

theorem joint_request (a : NodeTask) :
    (jointRequest a).length ≤ nodeCap a := bundle_size a.k a.K a.Z a.bs a.qs a.t a.v

theorem joint_node {Q : Type} [Fintype Q] {p : Table Q} {q : Q} {a : NodeTask}
    (h : nodeValid p q a) :
    Nonempty (Turing.TM2OutputsInTime (jointMachine p q) (jointRequest a)
      (some a.y) (nodePrice bundleProgram.time a)) := by
  obtain ⟨le,r,i,hi,run⟩ := h
  obtain ⟨g⟩ := joint_steps a.k a.K a.Z a.bs a.qs a.t a.v run hi
  exact ⟨⟨g.toEvalsTo,g.steps_le_m.trans (Nat.add_le_add_left (poly_mono _ le) _)⟩⟩

theorem joint_list {Q : Type} [Fintype Q] (p : Table Q) (q : Q) (xs : List NodeTask)
    (h : ∀ a ∈ xs, nodeValid p q a) :
    ∃ costs : List ℕ, List.Forall₂ (fun a m => Nonempty
      (Turing.TM2OutputsInTime (jointMachine p q) (jointRequest a) (some a.y) m)) xs costs ∧
        costs.sum ≤ (xs.map (nodePrice bundleProgram.time)).sum := by
  refine ⟨xs.map (nodePrice bundleProgram.time),?_,le_rfl⟩
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (joint_node (h a List.mem_cons_self)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

#print axioms tableProgram
#print axioms afterWord
#print axioms after_word
#print axioms bundleWord
#print axioms bundleRequest
#print axioms bundleCap
#print axioms bundleRun
#print axioms bundleProgram
#print axioms bundle_success
#print axioms bundle_size
#print axioms jointMachine
#print axioms joint_steps
#print axioms BundleExit
#print axioms NodeTask
#print axioms nodeWord
#print axioms nodeCap
#print axioms nodeValid
#print axioms nodePrice
#print axioms jointRequest
#print axioms joint_request
#print axioms joint_node
#print axioms joint_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device
open LP Mix Words History

variable {n : ℕ}

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

noncomputable def taskMachine := jointMachine depthBundle (.inl (.inl .first))

theorem task_machine (G : SignedGraph (Fin n)) (r : ℕ) :
    ∃ costs : List ℕ, List.Forall₂ (fun a m => Nonempty
      (Turing.TM2OutputsInTime taskMachine (jointRequest a) (some a.y) m)) (runTasks G r) costs ∧
        costs.sum ≤ taskCost bundleProgram.time G r :=
  joint_list depthBundle (.inl (.inl .first)) (runTasks G r)
    (fun a h => ((forest_run G r).2 a h).1)

theorem task_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := bundleProgram.time
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    ∃ costs : List ℕ, List.Forall₂ (fun t m => Nonempty
      (Turing.TM2OutputsInTime taskMachine (jointRequest t) (some t.y) m)) (runTasks G r) costs ∧
    (2 ≤ n → ((zTotal G r + costs.sum : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  intro δ r a P
  obtain ⟨len,eq,bound,steps⟩ := pricing_rate P G ε he q
  obtain ⟨costs,ok,le⟩ := task_machine G r
  refine ⟨len,eq,bound,costs,ok,fun hn => ?_⟩
  apply le_trans _ (steps hn)
  exact_mod_cast Nat.add_le_add_left le (zTotal G r)

#print axioms taskMachine
#print axioms task_machine
#print axioms task_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
