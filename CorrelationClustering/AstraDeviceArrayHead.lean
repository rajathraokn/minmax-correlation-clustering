import CorrelationClustering.AstraDeviceRawLabels
import CorrelationClustering.AstraDeviceReverseTail

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def arrayStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n)) (S U : Finset (Fin n))
    (p : Fin n → Option (Fin n)) (z : Tape) : Four Tape :=
  (protect (packedMask S) (protect (passRaw ps).reverse []),
    protect (packedMask U) (scaleTape Z),z,protect (rawLabels p) (matrixInput read))

def arrayHead := seqTable reverseTail setWidth (fun _ => .inl .start)

theorem array_head (U : Finset (Fin n)) (a t z v : Tape) :
    ∃ i ≤ 2*z.length+1+1+(6*n+3+1+12*(n+2)),
      Stops arrayHead (.inl .start,a,protect (packedMask U) t,z,v)
        (.inr (.inr .done),protect z.reverse a,protect (packedMask U) t,
          List.replicate (labelWidth n) false,v) i := by
  obtain ⟨i,hi,h⟩ := array_width U (protect z.reverse a) t v
  exact ⟨2*z.length+1+1+i,by omega,seq_stops (q := setWidth) (fun _ => .inl .start)
    (reverse_tail a (protect (packedMask U) t) z v) h⟩

#print axioms array_head
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
