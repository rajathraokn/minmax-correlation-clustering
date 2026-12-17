import CorrelationClustering.AstraDeviceRange

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem save_centre (x y a t v : Tape) :
    drive counter (2*x.length+1) (.store,a,protect y t,x,v) =
      some (.zeros,a,protect (x.reverse ++ y) t,[],unary x.length ++ v) := by
  induction x generalizing y v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega,
      show unary (x.length+1) = unary x.length ++ [true] from List.replicate_add ..]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::y) (true::v)

#print axioms save_centre
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem make_zeros (w : ℕ) (a t z v : Tape) :
    drive counter (w+1) (.zeros,a,t,z,unary w ++ (false::v)) =
      some (.next true,a,t,Bits.field w 0 ++ z,false::v) := by
  have eq (m : ℕ) : Bits.field m 0 = List.replicate m false := by
    induction m with
    | zero => rfl
    | succ m ih => simp [Bits.field,ih,List.replicate_succ]
  rw [eq]
  induction w generalizing z with
  | zero => rfl
  | succ w ih =>
    rw [List.replicate_add,List.append_assoc,
      show unary (w+1) = true::unary w from List.replicate_succ ..,List.cons_append]
    exact ih (false::z)

#print axioms make_zeros
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem begin_count (x a t v : Tape) :
    drive counter (3*x.length+3) (.start,a,t,x,v) =
      some (.next true,a,protect x.reverse t,Bits.field x.length 0,false::v) := by
  have h := save_centre x [] a t (false::v)
  rw [List.append_nil] at h
  have g := make_zeros x.length a (protect x.reverse t) [] v
  rw [List.append_nil] at g
  rw [show 3*x.length+3 = (2*x.length+1+(x.length+1))+1 by omega]
  change drive counter (2*x.length+1+(x.length+1)) (.store,a,protect [] t,x,false::v) = _
  rw [drive_join _ h]
  exact g

#print axioms begin_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem rewind_size (n : ℕ) (t z v : Tape) :
    drive counter (n+2) (.next true,[],t,z,unary n ++ (false::v)) =
      some (.next false,unary n,false::t,z,v) := by
  have gen (k : ℕ) (a : Tape) : drive counter (k+1)
      (.rewind,a,t,z,unary k ++ (false::v)) = some (.next false,unary k ++ a,false::t,z,v) := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [show unary (k+1) = true::unary k from List.replicate_succ ..,List.cons_append,
        show true::unary k = unary k ++ [true] by
          rw [← show unary (k+1) = true::unary k from List.replicate_succ ..]
          exact List.replicate_add ..,List.append_assoc]
      exact ih (true::a)
  have g := gen n []
  rw [List.append_nil] at g
  exact g

#print axioms rewind_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
