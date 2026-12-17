import PPetal
import CorrelationClustering.AstraDeviceBloomRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst


def bloomContext (a : NodeTask) (B M L : ℕ) :=
  pairBits (sproutContext a L B,M.bits)

noncomputable def bloomFlag (x : Tape) :=
  let v := extractPrefix x
  let h := extractPrefix v
  let l := extractPrefix (discardPrefix h)
  let s := pairBits (pairBits (extractPrefix h,pairBits (WordList.lengthBits l,discardPrefix x)),
    discardPrefix v)
  twigRun (budJoin (pairBits (s,tipFill x)))

noncomputable def bloomFlagProgram : PolyComputes bloomFlag := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have h := a.comp a
  have l := (h.comp b).comp a
  have q := (l.comp WordList.lengthBits_computes).pair b
  have s := ((h.comp a).pair q).pair (a.comp b)
  have f := ((s.pair tipFillProgram).comp budJoinProgram).comp twigProgram
  unfold bloomFlag
  simpa only [Function.comp_def] using f

theorem bloom_twig (w : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    twigRun (twigSource w S B r K Z) = flagWords (bloomMask w S B r K Z) := by
  let k := (startWord n r).1.1
  let L := (scaleWord k Z).1.2.1
  let M := (thresholdWord B Z 1).1
  let vs := List.finRange n
  let get := (meterMatrix vs w).1
  let grid := (sourceGrid vs get S (count K Z).1 (scaleWord k Z).1.1 L k M).1.1.1
  have e := sprout_clip (packedMask grid.1.2) (256*(128*Z)) M (stretchRows (denseRows w))
  rw [show (packedMask grid.1.2).length = n by simp [packedMask]] at e
  have u : 128*Z = (scaleWord k Z).1.1 := by rw [scaleWord_eq]
  change _ = flagWords (twigGrid k K Z L (min M n) (packedMask S)
    (stretchRows (denseRows w)) (budRows w S B r K Z))
  rw [twigGrid,gate_grid w S k K Z L M,e,periphery_mask,u,twig_cover,List.nil_append]
  exact twig_run _ _ _

theorem bloom_flag (w : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask w S B r K Z
    let L := (scaleWord a.k Z).1.2.1
    let M := min (thresholdWord B Z 1).1 n
    bloomFlag (bloomContext a (min B n) M L) = flagWords (bloomMask w S B r K Z) := by
  intro a L M
  have eq : WordList.lengthBits (trialList L) = L.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have h := tip_fill w S B r K Z
  change tipFill (bloomContext a (min B n) M L) = _ at h
  have j := bud_join w S B r K Z
  change budJoin (pairBits (sproutSeed a.k L M (sheetDense a),_)) = _ at j
  unfold sproutSeed at j
  rw [bloomFlag,h]
  simp only [bloomContext,sproutContext,extractPrefix_pairBits,discardPrefix_pairBits,eq,j,bloom_twig]

def bloomInput (bs : Tape) (K Z : ℕ) (out : Tape) :=
  pairBits (pairBits (K.bits,pairBits (trialList Z,flagWords bs)),out)

noncomputable def bloomSeed (x : Tape) :=
  let v := extractPrefix x
  let z := discardPrefix v
  let flags := discardPrefix z
  let p := extractPrefix (discardPrefix x)
  let xs := vineBase (pairBits (flags,(discardPrefix p).tail))
  let d := pairBits (extractPrefix v,pairBits (extractPrefix z,pairBits (flags,xs)))
  discardPrefix (stemRestore (pairBits (d,pairBits (extractPrefix p,[]))))

noncomputable def bloomSeedProgram : PolyComputes bloomSeed := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := a.comp b
  have flags := z.comp b
  have p := b.comp a
  have xs := (flags.pair ((p.comp b).comp WordOperations.tail_computes)).comp vineBaseProgram
  have d := (a.comp a).pair ((z.comp a).pair (flags.pair xs))
  have s := d.pair ((p.comp a).pair (const_computes []))
  have h := (s.comp stemRestoreProgram).comp b
  unfold bloomSeed
  simpa only [Function.comp_def] using h

theorem bloom_info (w : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask w S B r K Z
    let L := (scaleWord a.k Z).1.2.1
    let M := min (thresholdWord B Z 1).1 n
    discardPrefix (stemRestore (pairBits (stemDense a,pairBits ((min B n).bits,[])))) =
      bloomContext a (min B n) M L := by
  intro a L M
  have len : a.bs.length = n := by
    change (packedMask S).length = n
    simp [packedMask]
  have k : a.k = rounds n := congrArg Prod.fst (startWord_spec n r).1
  have z : a.Z = Z := rfl
  have e : WordList.lengthBits (flagWords a.bs) = n.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map,len]
  have t : WordList.lengthBits (trialList Z) = Z.bits := by
    rw [trialList,WordList.lengthBits_encode,List.length_replicate]
  have q : WordList.repeatWords (pairBits (stemBits n.bits,[])) = trialList a.k := by
    rw [WordList.repeatWords_pair,stem_rounds,k,trialList]
  have l : L = lightZ (rounds n) Z := by unfold L; rw [scaleWord_eq,k]
  simp only [stemRestore,stemSetup,stemDense,extractPrefix_pairBits,
    discardPrefix_pairBits,z,e,q,t,value_bits,stem_light,stem_test,UnaryResources.lengthBits_eq,
    stem_rounds,len,stem_threshold,bloomContext,sproutContext,sheetDense,denseRequest,
    flagRequest,l,k,M]

theorem bloom_seed (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (B K Z : ℕ) (hb : B ≤ n) (t : Tape) :
    let a := nodeTask (slotQuery r x fee) S B r K Z
    let L := (scaleWord a.k Z).1.2.1
    let M := min (thresholdWord B Z 1).1 n
    bloomSeed (bloomInput (packedMask S) K Z (UnitBox.wirePair (UnitBox.pointWord B x) t)) =
      bloomContext a (min B n) M L := by
  intro a L M
  have parent : vineParent (packedMask S).length (List.ofFn x) = a.qs := by
    rw [show (packedMask S).length = n by simp [packedMask]]
    exact root_cells r x fee
  rw [← dist_reply]
  simp only [bloomSeed,bloomInput,distReply,extractPrefix_pairBits,discardPrefix_pairBits,
    List.tail_cons,vine_base,parent]
  rw [← petal_wire]
  have hd : pairBits (K.bits,pairBits (trialList Z,pairBits (flagWords (packedMask S),
      UnitBox.wireRow a.qs))) = stemDense a := rfl
  rw [hd]
  have h := bloom_info (slotQuery r x fee) S B r K Z
  rw [min_eq_left hb] at h ⊢
  exact h

noncomputable def bloomBuild (x : Tape) :=
  let c := bloomSeed x
  let z := extractPrefix (discardPrefix (extractPrefix x))
  let p := pairBits (pairBits (bloomFlag c,z),discardPrefix x)
  limbJoin (pairBits (petalSetup p,c))

noncomputable def bloomBuildProgram : PolyComputes bloomBuild := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := (a.comp b).comp a
  have p := ((bloomSeedProgram.comp bloomFlagProgram).pair z).pair b
  have h := ((p.comp petalSetupProgram).pair bloomSeedProgram).comp limbJoinProgram
  unfold bloomBuild
  simpa only [Function.comp_def] using h

theorem bloom_build (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (hr : 0 < r) (S : Finset (Fin n)) (B K Z : ℕ)
    (hb : B ≤ n) (t : Tape) :
    let w := slotQuery r x fee
    let a := nodeTask w S B r K Z
    let L := (scaleWord a.k Z).1.2.1
    let M := min (thresholdWord B Z 1).1 n
    let out := UnitBox.wirePair (UnitBox.pointWord B x) t
    bloomBuild (bloomInput (packedMask S) K Z out) =
      cullRequest a (L,min B n,M,(UnitBox.wireSplit a.v).2) := by
  intro w a L M out
  let c := bloomContext a (min B n) M L
  have f : bloomFlag c = flagWords (bloomMask w S B r K Z) := bloom_flag w S B r K Z
  have s : bloomSeed (bloomInput (packedMask S) K Z out) = c :=
    bloom_seed r x fee S B K Z hb t
  obtain ⟨⟨H,mask⟩,src,jobs⟩ := bloom_jobs r x fee hr S B K Z
  change bloomMask w S B r K Z = _ at mask
  rw [mask] at src jobs
  have k : a.k = rounds n := congrArg Prod.fst (startWord_spec n r).1
  have eq : limbRun (petalSetup (petalInput (packedMask H) Z out)) =
      (UnitBox.wireSplit a.v).2 := by
    have e := petal_reply r x fee Z B H t src
    have j := congrArg extractPrefix e
    rw [petalRun,extractPrefix_pairBits,extractPrefix_pairBits,← k] at j
    rw [min_eq_left hb] at jobs
    exact j.trans jobs
  rw [bloomBuild,s,f,mask]
  simp only [bloomInput,extractPrefix_pairBits,discardPrefix_pairBits]
  change limbJoin (pairBits (petalSetup (petalInput (packedMask H) Z out),c)) = _
  simp only [limbJoin,c,bloomContext,cullRequest,extractPrefix_pairBits,
    discardPrefix_pairBits,eq]

noncomputable def bloomRun :=
  ((((((bundleRun ∘ refill) ∘ sheetRestore) ∘ gateInsert) ∘ weaveRestore) ∘ sproutMake)
    ∘ cullMake) ∘ bloomBuild

noncomputable def bloomProgram : PolyComputes bloomRun := bloomBuildProgram.comp cullBatchProgram

theorem bloom_node (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (hr : 0 < r) (S : Finset (Fin n)) (B K Z : ℕ)
    (hb : B ≤ n) (t : Tape) :
    let a := nodeTask (slotQuery r x fee) S B r K Z
    let out := UnitBox.wirePair (UnitBox.pointWord B x) t
    bloomRun (bloomInput (packedMask S) K Z out) = nodeWord a := by
  intro a out
  let w := slotQuery r x fee
  let L := (scaleWord a.k Z).1.2.1
  let M := min (thresholdWord B Z 1).1 n
  let jobs := (UnitBox.wireSplit a.v).2
  obtain ⟨ok,ds,hm⟩ := bud_actual w S B r K Z
  have h := repack_node w S B r K Z
  have e : bloomBuild (bloomInput (packedMask S) K Z out) =
      cullRequest a (L,min B n,M,jobs) := bloom_build r x fee hr S B K Z hb t
  rw [bloomRun,Function.comp_apply,e,Function.comp_apply,
    cull_make a (L,min B n,M,jobs) w S rfl rfl,Function.comp_apply,
    sprout_make a (cullFields a (L,min B n,M,jobs)) ok w S ds rfl rfl hm]
  exact weave_word a L (sproutList a (cullData a L (min B n) M jobs)) h ok.2.2.2.2

theorem bloom_size (S : Finset (Fin n)) (K Z : ℕ) (out : Tape) :
    (bloomInput (packedMask S) K Z out).length = 4*K.size+8*Z+8*n+5+out.length := by
  have h : (packedMask S).length = n := by simp [packedMask]
  simp only [bloomInput,pairBits_length,spool_mask,trial_size,h,← Nat.size_eq_bits_len]
  omega

theorem bloom_machine_root (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) (t out : Tape)
    (run : UnitBox.RootResult (UnitBox.graphKeys (List.finRange n) G.pos G.neg r n) t out) :
    let vs := List.finRange n
    (out = UnitBox.wirePair [] t ∧ cluster G r = id) ∨
    ∃ B ≤ n, ∃ x : Fin (boxCols vs r).length → ℚ,
      roundArray vs (UnitBox.pointTable vs r x) B r = cluster G r ∧
      ∀ (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (K Z : ℕ),
        Nonempty (Turing.TM2OutputsInTime bloomProgram.program.machine
          (bloomInput (packedMask S) K Z out)
          (some (nodeWord (nodeTask (slotQuery r x fee) S B r K Z)))
          (bloomProgram.time.eval (4*K.size+8*Z+8*n+5+out.length))) := by
  intro vs
  rcases root_reply G r t out run with h | ⟨B,hB,x,eq,reply⟩
  · exact Or.inl h
  · refine Or.inr ⟨B,hB,x,eq,?_⟩
    intro fee S K Z
    have e : bloomRun (bloomInput (packedMask S) K Z out) =
        nodeWord (nodeTask (slotQuery r x fee) S B r K Z) := by
      rw [reply fee]
      exact bloom_node r x fee hr S B K Z hB _
    have machine := bloomProgram.outputs (bloomInput (packedMask S) K Z out)
    rw [e,bloom_size] at machine
    exact ⟨machine⟩

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 9000000

/-- Compose with the verified depth-two interpreter. The caller supplies
only the parent subset, count, unary scale and successful root reply. -/
theorem bloom_labels (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (hr : 0 < r) (S : Finset (Fin n)) (B K Z : ℕ)
    (hb : B ≤ n) (t : Tape) (hn : 0 < n) (hk : K ≤ n+Z) :
    let a := nodeTask (slotQuery r x fee) S B r K Z
    let out := UnitBox.wirePair (UnitBox.pointWord B x) t
    Nonempty (Turing.TM2OutputsInTime (preparedMachine bloomProgram)
      (bloomInput (packedMask S) K Z out) (some a.y)
      (93217639*a.D + bloomProgram.time.eval (4*K.size+8*Z+8*n+5+out.length))) := by
  intro a out
  let input := bloomInput (packedMask S) K Z out
  have e : bloomRun input = nodeWord a := bloom_node r x fee hr S B K Z hb t
  have v := node_valid hn (slotQuery r x fee) S B r K Z hk
  have h := prepared_output bloomProgram (Polynomial.C input.length) a input e
    (by rw [Polynomial.eval_C]) v
  rw [nodePrice,Polynomial.eval_comp,Polynomial.eval_C] at h
  have len : input.length = 4*K.size+8*Z+8*n+5+out.length := bloom_size _ _ _ _
  rw [len] at h
  exact h

theorem bloom_machine_labels (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) (t out : Tape)
    (run : UnitBox.RootResult (UnitBox.graphKeys (List.finRange n) G.pos G.neg r n) t out)
    (hn : 0 < n) :
    let vs := List.finRange n
    (out = UnitBox.wirePair [] t ∧ cluster G r = id) ∨
    ∃ B ≤ n, ∃ x : Fin (boxCols vs r).length → ℚ,
      roundArray vs (UnitBox.pointTable vs r x) B r = cluster G r ∧
      ∀ (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (K Z : ℕ), K ≤ n+Z →
        let a := nodeTask (slotQuery r x fee) S B r K Z
        Nonempty (Turing.TM2OutputsInTime (preparedMachine bloomProgram)
          (bloomInput (packedMask S) K Z out) (some a.y)
          (93217639*a.D + bloomProgram.time.eval (4*K.size+8*Z+8*n+5+out.length))) := by
  intro vs
  rcases root_reply G r t out run with h | ⟨B,hB,x,eq,reply⟩
  · exact Or.inl h
  · refine Or.inr ⟨B,hB,x,eq,?_⟩
    intro fee S K Z hk
    rw [reply fee]
    exact bloom_labels r x fee hr S B K Z hB _ hn hk


#print axioms bloomContext
#print axioms bloomFlag
#print axioms bloomFlagProgram
#print axioms bloom_twig
#print axioms bloom_flag
#print axioms bloomInput
#print axioms bloomSeed
#print axioms bloomSeedProgram
#print axioms bloom_info
#print axioms bloom_seed
#print axioms bloomBuild
#print axioms bloomBuildProgram
#print axioms bloom_build
#print axioms bloomRun
#print axioms bloomProgram
#print axioms bloom_node
#print axioms bloom_size
#print axioms bloom_machine_root
#print axioms bloom_labels
#print axioms bloom_machine_labels
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
