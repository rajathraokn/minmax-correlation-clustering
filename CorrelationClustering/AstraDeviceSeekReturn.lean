import CorrelationClustering.AstraDeviceSeekKeys

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem seek_back (h : Bool) (x a t z v : Tape) :
    drive seekKeys (3*x.length+1) (.back h,a,t,protect x z,v) =
      some (.label h,(if h then a else tagged x.reverse ++ a),t,false::z,v) := by
  induction x generalizing a with
  | nil => cases h <;> rfl
  | cons c x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    cases h
    · exact ih (true::c::a)
    · exact ih a

#print axioms seek_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def cmpTime (x y : Tape) := 3*max x.length y.length+1+(3*x.length+2)

theorem seek_compare (x y a t z v : Tape) :
    drive seekKeys (cmpTime x y) (.cmp true,protect x a,protect y t,false::z,v) =
      some (.label (decide (y = x)),(if y = x then a else protect x a),t,false::z,logged y v) := by
  have h := seek_cmp true x y a t (false::z) v
  rw [Bool.true_and,show decide (x = y) = decide (y = x) by simp [eq_comm],← tagged_protect] at h
  rw [cmpTime,drive_join _ h]
  have g := seek_back (decide (y = x)) x.reverse
    (edit (ifMiss (decide (y = x)) false) a) t z (logged y v)
  rw [List.length_reverse,List.reverse_reverse] at g
  by_cases eq : y = x
  · simp only [eq,decide_true,if_true] at g ⊢
    exact g
  · simp only [eq,decide_false,if_false,tagged_protect x a] at g ⊢
    exact g

#print axioms seek_compare
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem seek_label (h : Bool) (x a t z v : Tape) :
    drive seekKeys (3*x.length+1) (.label h,a,protect x t,z,v) =
      some ((if h then SeekKeyPC.restore else .cmp true),a,t,
        (if h then tagged x.reverse ++ z else z),logged x v) := by
  induction x generalizing z v with
  | nil => cases h <;> rfl
  | cons c x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc,seek_move]
    cases h
    · exact ih z (c::true::v)
    · exact ih (true::c::z) (c::true::v)

#print axioms seek_label
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem seek_restore (a t z v : Tape) :
    drive seekKeys (v.length+1) (.restore,a,t,z,v) =
      some (.next,a,v.reverse ++ t,z,[]) := by
  induction v generalizing t with
  | nil => rfl
  | cons b v ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::t)

#print axioms seek_restore
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
