import CorrelationClustering.AstraDeviceLeafRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def leafTransfer (n : ℕ) := n*(2*labelWidth n+1)+1

theorem leaf_finish (xs : List (Fin n)) (t v : Tape) (len : xs.length = n) :
    Stops leafTable (.drain,[],t,writtenIds xs [],v)
      (.done,[],t,[],writtenIds xs v) (leafTransfer n+leafTransfer n) := by
  have a := leaf_drain [] t (writtenIds xs []) v
  have b := leaf_out (writtenIds xs []).reverse t v
  rw [List.reverse_reverse,leaf_write,List.length_reverse] at b
  rw [List.append_nil] at a
  have h := stops_after a b
  simpa only [written_length,len,List.length_nil,Nat.add_zero,leafTransfer] using h

#print axioms leaf_finish
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def leafMachine := seqTable counter leafTable (fun _ => .start)
def leafTime (n : ℕ) :=
  countCost n (labelWidth n)+1+(labelWidth n+1+(n+1+
    (n*(3*labelWidth n+2)+1+(leafTransfer n+leafTransfer n))))

theorem leaf_run (n : ℕ) (t v : Tape) :
    Stops leafMachine (.inl .start,unary n,t,wordBits (n := n) none,v)
      (.inr .done,[],t,[],writtenIds (List.finRange n) v) (leafTime n) := by
  let x := wordBits (n := n) none
  let xs := List.finRange n
  let ys := candidates xs v
  have w : x.length = labelWidth n := field_length _ _
  have len : xs.length = n := List.length_finRange
  have g := counter_run n x t v
  dsimp only at g
  rw [w,vertex_stream] at g
  have a := leaf_clear x t (unary n ++ (false::ys))
  rw [w] at a
  have r := leaf_rows xs t [] v
  rw [len] at r
  exact seq_stops (q := leafTable) (fun _ => .start) g
    (stops_after a (stops_after (leaf_count n [false] t ys)
      (stops_after r (leaf_finish xs t v len))))

#print axioms leaf_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem leaf_time (n : ℕ) : leafTime n ≤ 63*(n+2)^3 := by
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold leafTime leafTransfer
  nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),count_cap n]

#print axioms leaf_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
