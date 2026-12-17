import CorrelationClustering.AstraDeviceLookup

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem compare_tail (b x y : Bool) (xs ys : Tape) :
    ((b && (x == y)) && decide (xs = ys)) = (b && decide (x::xs = y::ys)) := by
  cases b <;> cases x <;> cases y <;> simp

#print axioms compare_tail
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem lookup_empty (x y v : Tape) :
    Stops lookup (.seek,x,false::y,[],v) (.halt false,x,v.reverse ++ (false::y),[],[])
      (v.length+2) := by
  exact ⟨(restore_table false x (false::y) v).1,rfl⟩

#print axioms lookup_empty
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem compare_bits (b : Bool) (x y t u v : Tape) (len : y.length = x.length) :
    drive lookup (x.length+1) (.compare b,x,y ++ t,u,v) =
      some (.rewind (b && decide (x = y)),[],t,x.reverse ++ u,y.reverse ++ v) := by
  induction x generalizing b y u v with
  | nil =>
    have : y = [] := by simpa using len
    subst y
    cases b <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => simp at len
    | cons d ys =>
      rw [List.length_cons,drive]
      change drive lookup (xs.length+1)
        (.compare (b && (a == d)),xs,ys ++ t,a::u,d::v) = _
      rw [ih _ _ _ _ (by simpa using len),compare_tail]
      simp

#print axioms compare_bits
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem lookup_record (x y t v : Tape) (len : y.length = x.length) :
    drive lookup (2*x.length+3) (.seek,x,true::(y ++ t),[],v) =
      some ((if y = x then Phase.restore true else Phase.seek),x,t,[],y.reverse ++ (true::v)) := by
  rw [show 2*x.length+3 = (x.length+1)+(x.reverse.length+1)+1 by simp; omega,
    drive,lookup_front]
  dsimp only [Option.bind]
  have h := compare_bits true x y t [] (true::v) len
  rw [List.append_nil] at h
  rw [drive_join lookup h,rewind_keys]
  simp [eq_comm]

#print axioms lookup_record
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
