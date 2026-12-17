import CorrelationClustering.AstraDeviceJobMachine

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem job_compare (h s : Bool) (x y a t z v : Tape) (len : x.length = y.length) :
    drive jobMachine (3*x.length+1) (.check h s,protect x a,protect y t,z,v) =
      some (.rewind (h || (s && decide (x = y))),a,false::t,pushChunk y z,true::pushChunk x v) := by
  induction x generalizing s y z v with
  | nil => cases y with
    | nil => simp only [decide_true,Bool.and_true]; rfl
    | cons => simp at len
  | cons b x ih =>
    cases y with
    | nil => simp at len
    | cons c y =>
      have e : (s && decide (b::x = c::y)) = ((s && (b == c)) && decide (x = y)) := by
        cases b <;> cases c <;> simp
      rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
        park_cons,park_cons,e]
      exact ih (s && (b == c)) y (true::c::z) (true::b::v) (by simpa using len)

#print axioms job_compare
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem job_rewind (h : Bool) (x a t z v : Tape) :
    drive jobMachine (3*x.length+1) (.rewind h,a,t,protect x z,v) =
      some (.scan h,a,pushChunk x t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ih (true::b::t)

#print axioms job_rewind
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem job_restore (h : Bool) (x a t z v : Tape) :
    drive jobMachine (3*x.length+1) (.restore h,a,t,z,protect x v) =
      some (.back h,true::pushChunk x a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ih (true::b::a)

#print axioms job_restore
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem job_drop (x a t z v : Tape) :
    drive jobMachine (2*x.length+1) (.drop,a,protect x t,z,v) =
      some (.start,a,t,z,v) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih

#print axioms job_drop
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
