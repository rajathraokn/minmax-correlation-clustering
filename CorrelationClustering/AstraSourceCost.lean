import CorrelationClustering.AstraSource

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Exactly k bit requests remain. A busy word has already fetched its label. -/
def storePending (b k : ℕ) (xs : List (Fin n)) :
    Phase n (List (Fin n)) → Prop
  | .idle l => l = xs ∧ k = xs.length*b
  | .busy _ _ j _ next => next = (fun _ => xs) ∧ j < b ∧ k+j = xs.length*b+b

theorem pending_after (xs : List (Fin n)) (b k : ℕ) (i : Fin n) (v : Option ℕ)
    (j acc : ℕ) (r : Bool) (hj : j < b) (hk : k+1+j = xs.length*b+b) :
    storePending b k xs (after b i v j acc (fun _ => xs) r) := by
  unfold after
  dsimp only
  split
  · exact ⟨rfl,by omega,by omega⟩
  · exact ⟨rfl,by omega⟩

#print axioms pending_after
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def fetchFee (c : Fin n → ℕ) : Phase n (List (Fin n)) → ℕ
  | .idle (i::_) => c i
  | _ => 0

/-- Count actual calls to the label provider on the compiled controller path.
The result holds for every initial tape and for repeated vertices. -/
theorem fetch_control {w : ℕ} (lab : Fin n → Option (Fin n))
    (c : Fin n → ℕ) (base b : ℕ) (hb : 0 < b)
    (k : ℕ) (s : Phase n (List (Fin n))) (h : Tape)
    (xs : List (Fin n)) (hs : storePending b k xs s) :
    simControl (Words.compile (w := w) base b (storeLabels lab)) (fetchFee c) k s h =
      (xs.map c).sum := by
  induction k generalizing s h xs with
  | zero =>
    rw [simControl]
    cases s with
    | busy i v j a next =>
      simp only [storePending] at hs
      omega
    | idle l =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp only [storePending,List.length_cons,Nat.succ_mul] at hs
        omega
  | succ k ih =>
    cases s with
    | idle l =>
      obtain ⟨rfl,hk⟩ := show l = xs ∧ k+1 = xs.length*b from hs
      cases l with
      | nil => simp at hk
      | cons i l =>
        rw [List.length_cons,Nat.succ_mul] at hk
        simp only [simControl,Words.compile,storeLabels,fetchFee,List.map_cons,List.sum_cons]
        congr 1
        apply ih
        apply pending_after
        · exact hb
        · omega
    | busy i v j a next =>
      simp only [storePending] at hs
      obtain ⟨rfl,hj,hk⟩ := hs
      simp only [simControl,Words.compile,fetchFee,zero_add]
      apply ih
      exact pending_after xs b k i v j a _ hj hk

#print axioms fetch_control
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

variable {A : Type}

def sourceTraffic (s : LabelSource n A) (code : A → Option (Fin n)) (h : Tape) :=
  let b := labelWidth n
  let step := Words.compile (w := (n*b).size) 0 b (storeSource s code).1
  simControl step (fetchFee (fun i => (sourceRead s i).2)) (n*b) (.idle (List.finRange n)) h

theorem sourceTraffic_eq (s : LabelSource n A) (code : A → Option (Fin n)) (h : Tape) :
    sourceTraffic s code h = sweepCost s := by
  apply fetch_control _ _ _ _ (labelWidth_pos n)
  exact ⟨rfl,by rw [List.length_finRange]⟩

#print axioms sourceTraffic_eq
end CorrelationClustering.Astra.Exec.Bits.Radial
