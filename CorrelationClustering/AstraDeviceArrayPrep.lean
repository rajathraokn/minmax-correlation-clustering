import CorrelationClustering.AstraDeviceLoadArray
import CorrelationClustering.AstraDeviceArrayHead

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def arrayBody := seqTable loadArray markArray (fun _ => .start)

theorem array_body (p : Fin n → Option (Fin n)) (a t v : Tape) :
    Stops arrayBody (.inl .start,a,t,List.replicate (labelWidth n) false,protect (rawLabels p) v)
      (.inr .done,opackMarked (optionWords p (List.finRange n)) a,t,[],v)
      (labelWidth n+2*(n*labelWidth n)+3+1+arrayTime n (labelWidth n)) := by
  have h := load_array (labelWidth n) a t (rawLabels p) v
  rw [raw_length] at h
  exact seq_stops (q := markArray) (fun _ => .start) h (mark_labels p a t v)

theorem array_charge (hn : 0 < n) :
    1+1+(6*n+3+1+12*(n+2))+1+
      (labelWidth n+2*(n*labelWidth n)+3+1+arrayTime n (labelWidth n))+1 ≤ passBudget n := by
  have h : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold arrayTime
  nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),Nat.zero_le (n^2)]

def arrayPrep := seqTable arrayHead arrayBody (fun _ => .inl .start)

theorem array_prep (hn : 0 < n) (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (S U : Finset (Fin n)) (p : Fin n → Option (Fin n)) (prev : RetainTable n)
    (z : Tape) (len : prev.length ≤ n) :
    let tail := childTail S prev z
    ∃ i, i+1 ≤ 3*passBudget n + 2*z.length ∧
      Stops arrayPrep (.inl (.inl .start),arrayStart read Z ps S U p tail)
        (.inr (.inr .done),wordStart read Z ps S U p tail) i := by
  intro tail
  let a := protect (packedMask S) (protect (passRaw ps).reverse [])
  obtain ⟨i,hi,h⟩ := array_head U a (scaleTape Z) tail (protect (rawLabels p) (matrixInput read))
  have g := array_body p (protect tail.reverse a) (protect (packedMask U) (scaleTape Z))
    (matrixInput read)
  have c := array_charge hn
  have s : tail.length ≤ passBudget n + z.length := child_tail_size S prev z len hn
  exact ⟨i+1+(labelWidth n+2*(n*labelWidth n)+3+1+arrayTime n (labelWidth n)),by omega,
    seq_stops (q := arrayBody) (fun _ => .inl .start) h g⟩

#print axioms array_body
#print axioms array_charge
#print axioms array_prep
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
