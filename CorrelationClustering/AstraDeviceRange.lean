import CorrelationClustering.AstraDeviceTicks

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def unary (n : ℕ) := List.replicate n true

theorem count_up (n w : ℕ) (t v : Tape) :
    drive counter (n*(4*w+3)) (.next true,unary n,t,Bits.field w 0,v) =
      some (.next true,[],t,Bits.field w n,unary n ++ v) := by
  have gen (k : ℕ) (a : Tape) :
      drive counter (k*(4*w+3)) (.next true,unary k ++ a,t,Bits.field w 0,v) =
        some (.next true,a,t,Bits.field w k,unary k ++ v) := by
    induction k generalizing a with
    | zero => simp [drive,unary]
    | succ k ih =>
      rw [Nat.succ_mul,show unary (k+1) = unary k ++ [true] by
        exact List.replicate_add ..,List.append_assoc,List.singleton_append]
      rw [drive_join _ (ih (true::a))]
      rw [show unary k ++ [true] = true::unary k by
        rw [← show unary (k+1) = unary k ++ [true] from List.replicate_add ..]
        exact List.replicate_succ ..]
      exact tick_up w k a t (unary k ++ v)
  simpa only [List.append_nil] using gen n []

#print axioms count_up
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def vertexStream (w : ℕ) (xs : List ℕ) (v : Tape) :=
  xs.foldr (fun i a => protect (Bits.field w (i+1)).reverse a) v

theorem count_down (n w : ℕ) (t v : Tape) :
    drive counter (n*(4*w+4)) (.next false,unary n,t,Bits.field w n,v) =
      some (.next false,[],unary n ++ t,Bits.field w 0,vertexStream w (List.range n) v) := by
  induction n generalizing t v with
  | zero => simp [drive,unary,vertexStream]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm,show unary (n+1) = true::unary n from List.replicate_succ ..,
      drive_join _ (tick_down w n (unary n) t v)]
    rw [show true::unary n = unary n ++ [true] by
      rw [← show unary (n+1) = true::unary n from List.replicate_succ ..]
      exact List.replicate_add ..,List.append_assoc,List.singleton_append]
    simp only [vertexStream,List.range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil]
    exact ih _ _

#print axioms count_down
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words

theorem vertex_stream (n : ℕ) (v : Tape) :
    vertexStream (labelWidth n) (List.range n) v = candidates (List.finRange n) v := by
  rw [← List.map_coe_finRange]
  induction List.finRange n with
  | nil => rfl
  | cons x xs ih =>
    change protect (wordBits (some x)).reverse (vertexStream _ (xs.map Fin.val) v) = _
    rw [ih]
    rfl

#print axioms vertex_stream
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
