import CorrelationClustering.AstraDeviceCounterRepeat

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def counterFeed := seqTable counterRepeat counterRecycle (fun _ => RecyclePC.clear)
def counterFeedCost (m n w : ℕ) := m*(counterCycleCost n w+2)+1+1+(n+1)

theorem counter_feed (m n : ℕ) (x t v : Tape) :
    Stops counterFeed (.inl (.inr false),unary n,unary m ++ (false::t),x,v)
      (.inr .done,[false],t,false::x,(vertexStream x.length (List.range n))^[m] v)
      (counterFeedCost m n x.length) := by
  exact seq_stops (q := counterRecycle) (fun _ => .clear)
    (counter_repeat m n x t v) (counter_clear n t x _)

#print axioms counter_feed
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem counter_words (ps : List (GridPass n)) (v : Tape) :
    (vertexStream (labelWidth n) (List.range n))^[ps.length] v = seriesAux centreAux ps v := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons,Function.iterate_succ_apply',ih,vertex_stream,seriesAux]
    rfl

#print axioms counter_words
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
