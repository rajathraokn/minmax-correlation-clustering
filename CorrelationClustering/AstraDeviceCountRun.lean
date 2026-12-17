import CorrelationClustering.AstraDeviceFinish

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def countCost (n w : ℕ) := 8*n*w+9*n+6*w+9

/-- No binary list of indices is supplied. The input word determines
the register width. The arbitrary suffix v and saved table t survive. -/
theorem counter_run (n : ℕ) (x t v : Tape) :
    let w := x.length
    Stops counter (.start,unary n,t,x,v)
      (.done,[false],t,x,unary n ++ (false::vertexStream w (List.range n) v))
      (countCost n w) := by
  intro w
  let u := protect x.reverse t
  have a := begin_count x (unary n) t v
  have b := count_up n w u (false::v)
  have c := rewind_size n u (Bits.field w n) v
  have d := count_down n w (false::u) v
  have e := end_count n x t (vertexStream w (List.range n) v)
  rw [show countCost n w = 3*w+3+(n*(4*w+3)+(n+2+(n*(4*w+4)+(3*w+n+4)))) by
    unfold countCost; ring]
  exact stops_after a (stops_after b (stops_after c (stops_after d e)))

#print axioms counter_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

def countedStart (c : Fin n) (t mask : Tape) : Config CountPC :=
  (.start,unary n,protect t [],(wordBits (some c)).reverse,mask)

theorem counter_stops (c : Fin n) (t mask : Tape) :
    Stops counter (countedStart c t mask) (.done,(singleKey c t mask).2)
      (countCost n (labelWidth n)) := by
  have h := counter_run n (wordBits (some c)).reverse (protect t []) mask
  dsimp only at h
  have len : (wordBits (some c)).length = labelWidth n := field_length _ _
  rw [List.length_reverse,len,vertex_stream] at h
  exact h

#print axioms counter_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
