import CorrelationClustering.AstraFlagLayer

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Serialize the entire label vector once on a blank binary log. -/
def emitLabels (f : Fin n → Fin n) : Tape × ℕ :=
  let b := labelWidth n
  let w := (n*b).size
  let step := Words.compile (w := w) 0 b (storeLabels (fun i => some (f i)))
  let s := Phase.idle (List.finRange n)
  let t := simulate step (n*b) s []
  (t.1.2,t.2+simControl step (compileFee w b (fun _ => b+2)) (n*b) s [])

theorem emitLength (f : Fin n → Fin n) :
    (emitLabels f).1.length ≤ n*labelWidth n*((n*labelWidth n).size+1) := by
  let b := labelWidth n
  let step := Words.compile (w := (n*b).size) 0 b (storeLabels (fun i => some (f i)))
  exact (History.blank_spec step (n*b) (.idle (List.finRange n))).2.2.1

#print axioms emitLength
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def readOutput (h : Tape) (x : Fin n) :=
  let b := labelWidth n
  let w := (n*b).size
  let step := Words.compile (w := w) 0 b (readLabel x)
  let t := simulate step b (.idle none) h
  ((match t.1.1 with
    | .idle (some r) => labelDecode n r
    | _ => none),t.2+simControl step (compileFee w b (fun _ => 1)) b (.idle none) h)

theorem emitRead (f : Fin n → Fin n) (x : Fin n) :
    let a := emitLabels f
    let r := readOutput a.1 x
    r.1 = some (f x) ∧ a.2+r.2 ≤ (n+2)^8 := by
  intro a r
  obtain ⟨eq,b⟩ := chargedLabel_spec (fun i => some (f i)) x
  refine ⟨eq,?_⟩
  apply le_trans _ b
  simp only [a,r,emitLabels,readOutput,chargedLabel,tapeLabel,labelCommands]
  exact (Nat.add_add_add_comm _ _ _ _).le

#print axioms emitRead
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Materialize the stored partition in vertex order with a single shared log. -/
def emitVector (f : Fin n → Fin n) :=
  let a := emitLabels f
  let r := (List.finRange n).map (fun i => readOutput a.1 i)
  (r.map Prod.fst,a.2+(r.map Prod.snd).sum)

theorem emitVector_spec (f : Fin n → Fin n) :
    (emitVector f).1 = (List.finRange n).map (fun x => some (f x)) ∧
    (emitVector f).2 ≤ (n+1)*(n+2)^8 := by
  have s : (emitLabels f).2 ≤ (n+2)^8 := by
    cases n with
    | zero => simp [emitLabels,simulate,simControl]
    | succ k => exact (Nat.le_add_right _ _).trans (emitRead f 0).2
  have b := Words.sum_le_length (List.finRange n) (fun x => (readOutput (emitLabels f).1 x).2)
    ((n+2)^8) (fun x _ => (Nat.le_add_left _ _).trans (emitRead f x).2)
  rw [List.length_finRange] at b
  simp only [emitVector,List.map_map,Function.comp_def,fun x => (emitRead f x).1]
  rw [Nat.add_mul,one_mul,Nat.add_comm (_ * _)]
  exact ⟨trivial,Nat.add_le_add s b⟩

#print axioms emitVector_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem emitBudget (G : SignedGraph (Fin n)) (f : Fin n → Fin n) {r : ℕ}
    (hn : 2 ≤ n) (hr : 4 ≤ r) : (emitVector f).2 ≤ (binaryWork G r)^2 := by
  have h : (n+1)*(n+2)^8 ≤ flagLayerCap n := by
    unfold flagLayerCap flagWork
    dsimp only
    ring_nf
    omega
  have bound : flagLayerCap n ≤ seedFee n r := meterSeed (flagMeter n) hn hr
  apply (emitVector_spec f).2.trans (h.trans (bound.trans ?_))
  have small : seedFee n r ≤ binaryWork G r := by unfold binaryWork; omega
  apply small.trans
  rw [sq]
  cases binaryWork G r with
  | zero => simp
  | succ k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

#print axioms emitBudget
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Interpret the ordered output vector as a labeling. -/
def vectorLabels (l : List (Option (Fin n))) (x : Fin n) :=
  (l[x.val]?.join).getD x

theorem vectorLabels_emit (f : Fin n → Fin n) :
    (emitVector f).1.length = n ∧ vectorLabels (emitVector f).1 = f := by
  rw [(emitVector_spec f).1]
  refine ⟨by simp,?_⟩
  funext x
  simp [vectorLabels,List.getElem?_eq_getElem,x.isLt]

#print axioms vectorLabels_emit
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- The driver emits a label for every vertex, including on the zero branch.
The counter includes log traffic and modeled word-controller costs. -/
def outputRun (G : SignedGraph (Fin n)) (r : ℕ) :=
  let a := meterDriver (flagMeter n) G r
  let out := emitVector a.1
  (out.1,a.2+out.2)

theorem output_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := outputRun G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((combinedAudit G r + runPayload G r + a.2 : ℕ) : ℝ) ≤
      4 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  let d := meterDriver (flagMeter n) G r
  obtain ⟨len,eq⟩ := vectorLabels_emit d.1
  obtain ⟨approx,base⟩ := flag_rate G ε he q
  refine ⟨len,eq.trans (meterDriver_spec (flagMeter n) G r).1,?_,fun hn => ?_⟩
  · change (G.maxCost (vectorLabels (emitVector d.1).1) : ℝ) ≤ _
    rw [eq]
    exact approx
  · have hd : 0 < δ := lt_min he one_pos
    have upper : δ ≤ 1 := min_le_right _ _
    have hr : 4 ≤ r := by
      apply Nat.cast_le (α := ℝ) |>.mp
      apply le_trans _ (Nat.le_ceil (4/δ))
      rw [le_div_iff₀ hd]
      norm_num
      linarith
    have c : ((emitVector d.1).2 : ℝ) ≤ ((n : ℝ)^(1600720/δ))^2 := by
      apply (Nat.cast_le.mpr (emitBudget G d.1 hn hr)).trans
      push_cast
      exact pow_le_pow_left₀ (by positivity) (binary_rate G hn δ hd upper) 2
    have b : ((combinedAudit G r + runPayload G r + d.2 : ℕ) : ℝ) ≤
        3*((n : ℝ)^(1600720/δ))^2 := base hn
    rw [show a.2 = d.2 + (emitVector d.1).2 from rfl,← Nat.add_assoc,Nat.cast_add]
    linarith only [b,c]

#print axioms output_rate
end CorrelationClustering.Astra.Exec.Bits.Radial
