import CorrelationClustering.AstraDeviceChildWidth

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def measureTime (n : ℕ) := leafTransfer n+(leafTransfer n+(2*labelWidth n+1+(2*labelWidth n+1)))

theorem child_dimensions (ids : List (Fin n)) (t : Tape) (hn : 0 < n) (len : ids.length = n) :
    Stops measureIds (.count,[],t,[],writtenIds ids [])
      (.done,unary n,writtenIds ids t,wordBits (n := n) none,[]) (measureTime n) := by
  have a := child_count ids.reverse [] t []
  rw [List.length_reverse,len,reclaim_written,List.append_nil,List.append_nil] at a
  have b := child_restore (unary n) t (writtenIds ids []).reverse
  rw [List.reverse_reverse,leaf_write,List.length_reverse,written_length,len,
    List.length_nil,Nat.add_zero] at b
  have ne : ids.reverse ≠ [] := by
    intro e
    have l := congrArg List.length e
    rw [List.length_reverse,len,List.length_nil] at l
    omega
  have c := child_size ids.reverse (unary n) t ne
  rw [reclaim_written] at c
  exact stops_after a (stops_after b c)

#print axioms child_dimensions
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def childKeys := seqTable measureIds leafMachine (fun _ => .inl .start)
def childKeyTime (n : ℕ) := measureTime n+1+leafTime n

/-- Recover both dimensions from returned labels and generate the
keys in matching order without traversing the caller's suffix. -/
theorem child_keys (ids : List (Fin n)) (t : Tape) (hn : 0 < n) (len : ids.length = n) :
    Stops childKeys (.inl .count,[],t,[],writtenIds ids [])
      (.inr (.inr .done),[],writtenIds ids t,[],writtenIds (List.finRange n) []) (childKeyTime n) := by
  exact seq_stops (q := leafMachine) (fun _ => .inl .start)
    (child_dimensions ids t hn len) (leaf_run n (writtenIds ids t) [])

#print axioms child_keys
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
