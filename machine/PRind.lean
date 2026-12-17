import PCrown
import CorrelationClustering.AstraDeviceRindRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

attribute [local instance] recordFinite
set_option synthInstance.maxSize 24576

def rindBegin (r : ℕ) (f : BarkFrame n) :=
  crownInput (packedMask f.S) f.B f.s f.K f.Z (sapData r f.w)

def rindEnd (r : ℕ) (f : BarkFrame n) (ys : List (List ℕ)) :=
  pairBits (rindBegin r f,pairBits (trialList r,crownWords ys))

theorem rind_ids (xs : List ℕ) : (twigIds xs).length = rindIds xs := by
  simp only [twigIds,rindIds,WordList.length_encode,List.map_map,Function.comp_def,
    List.length_map,List.length_cons,Nat.size_eq_bits_len]

theorem rind_words_size (ys : List (List ℕ)) : (crownWords ys).length = rindWords ys := by
  simp only [crownWords,rindWords,WordList.length_encode,List.map_map,Function.comp_def,
    List.length_map,rind_ids]

theorem rind_begin (r : ℕ) (f : BarkFrame n) : (rindBegin r f).length = rindInput r f := by
  have len : (packedMask f.S).length = n := by simp [packedMask]
  simp only [rindBegin,crownInput,pairBits_length,spool_mask,len,trial_size,
    rindInput,sapWire,petal_wire,Nat.size_eq_bits_len]
  omega

theorem rind_end (r : ℕ) (f : BarkFrame n) (ys : List (List ℕ)) :
    (rindEnd r f ys).length = rindReply r f ys := by
  simp only [rindEnd,pairBits_length,rind_begin,trial_size,rind_words_size,rindReply]
  omega

/-- The mask list or the next heavy command is read from the actual successor state. -/
def rindMasks : BarkState n → List Tape
  | .feed _ ps _ _ => ps.map packedMask
  | _ => []

def rindPush : BarkState n → List (ArborOp n)
  | .call _ _ _ _ _ _ a _ => [some a.via]
  | _ => []

theorem rind_push (f : BarkFrame n) (ys : List (List ℕ)) (st : List (BarkCont n)) :
    rindPush (barkStep (.feed f [] ys st)).1 = crownAction (f.h ys) f.p.1 := by
  rw [barkStep,crownAction]
  split <;> rfl

def RindEvent (r : ℕ) (x : BarkState n) (t : ℕ) : Prop :=
  match x with
  | .call B k (s+1) S K Z a _ =>
    let f : BarkFrame n := ⟨B,k,s,S,K,Z,a.dst⟩
    Nonempty (Turing.TM2OutputsInTime crownStartProgram.program.machine
      (rindBegin r f) (some (harvestList (rindMasks (barkStep x).1))) t)
  | .feed f [] ys _ =>
    Nonempty (Turing.TM2OutputsInTime crownFinishProgram.program.machine
      (rindEnd r f ys) (some (WordList.encode ((rindPush (barkStep x).1).map (arborCmd r)))) t)
  | _ => t = 0

theorem rind_start_event (r i : ℕ) (f : BarkFrame n) (ctx : RindFrame r i f) :
    crownStart (rindBegin r f) = harvestList (f.ds.map packedMask) := by
  have h := crown_start f.w f.S f.B r f.s f.K f.Z (rind_wide r i f ctx)
  have hk := ctx.2.1
  simpa only [rindBegin,BarkFrame.ds,BarkFrame.M,BarkFrame.p,hk,(startWord_spec n r).1] using h

theorem rind_finish_event (r i : ℕ) (f : BarkFrame n) (ctx : RindFrame r i f) :
    crownFinish (rindEnd r f f.answers) =
      WordList.encode ((crownAction (f.h f.answers) f.p.1).map (arborCmd r)) := by
  have t := crown_finish f.w f.S f.B r f.s f.K f.Z (rind_wide r i f ctx) f.light
  have hk := ctx.2.1
  rw [bark_frame]
  simpa only [rindEnd,rindBegin,BarkFrame.answers,BarkFrame.ds,BarkFrame.M,
    BarkFrame.p,BarkFrame.m,BarkFrame.get,hk] using t

theorem rind_event (r : ℕ) (x : BarkState n) (h : RindSafe r x) :
    RindEvent r x (rindPrice crownStartProgram.time crownFinishProgram.time r x) := by
  cases x with
  | call B k s S K Z a st =>
    cases s with
    | zero => rfl
    | succ s =>
      let f : BarkFrame n := ⟨B,k,s,S,K,Z,a.dst⟩
      change Nonempty (Turing.TM2OutputsInTime crownStartProgram.program.machine
        (rindBegin r f) (some (harvestList (f.ds.map packedMask)))
        (crownStartProgram.time.eval (rindInput r f)))
      rw [← rind_start_event r st.length f h.1,← rind_begin]
      exact ⟨crownStartProgram.outputs _⟩
  | feed f ps ys st =>
    cases ps with
    | cons _ _ => rfl
    | nil =>
      obtain ⟨ctx,eq,_⟩ := h
      simp only [crownLabels,List.map_nil,List.append_nil] at eq
      subst ys
      rw [RindEvent,rindPrice,rind_push,← rind_finish_event r st.length f ctx,← rind_end]
      exact ⟨crownFinishProgram.outputs _⟩
  | _ => rfl

theorem rind_machine_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let P := crownStartProgram.time
    let Q := crownFinishProgram.time
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (∃ t ≤ 4*binaryWork G r, barkTick^[t] (barkInitial G r,[]) =
      (.halt (barkVec (indexedRun G r).1),(arborRun G r).2)) ∧
    (2 ≤ n →
      (∀ i, RindEvent r (rindAt G r i) (rindPrice P Q r (rindAt G r i))) ∧
      ((zTotal G r + rindCost P Q G r : ℕ) : ℝ) ≤
        (9 + (4*rindFactor P Q : ℕ)) * ((n : ℝ)^(1600720/δ))^(rindDegree P Q+2)) := by
  intro δ r a P Q
  obtain ⟨len,eq,approx,cap⟩ := rind_rate P Q G ε he q
  exact ⟨len,eq,approx,bark_run G r,fun hn =>
    ⟨fun i => rind_event r _ (rind_safe G (by omega) r i),cap hn⟩⟩

#print axioms rindBegin
#print axioms rindEnd
#print axioms rind_ids
#print axioms rind_words_size
#print axioms rind_begin
#print axioms rind_end
#print axioms rindMasks
#print axioms rindPush
#print axioms rind_push
#print axioms RindEvent
#print axioms rind_start_event
#print axioms rind_finish_event
#print axioms rind_event
#print axioms rind_machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
