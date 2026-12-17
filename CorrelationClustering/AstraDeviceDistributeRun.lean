import CorrelationClustering.AstraDeviceDistribute

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem distribute_move (x y a z : Tape) :
    drive distribute (2*x.length+1) (.move,protect x a,[],z,y) =
      some (.count,false::a,[],z,x.reverse ++ y) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms distribute_move
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem distribute_count (x y a z : Tape) :
    Stops distribute (.count,a,y,z,x)
      (.done,unary x.length ++ a,x.reverse ++ y,z,[]) (x.length+1) := by
  induction x generalizing y a with
  | nil => exact ⟨rfl,rfl⟩
  | cons d x ih =>
    have h := ih (d::y) (true::a)
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    have eq : unary (x.length+1) ++ a = unary x.length ++ (true::a) := by
      rw [unary,unary,List.replicate_add,List.append_assoc]
      rfl
    rw [eq]
    exact ⟨h.1,rfl⟩

#print axioms distribute_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem distribute_finish (s a z u : Tape) :
    Stops distribute (.next,protect u.reverse a,s,z,[])
      (.done,unary u.length ++ (false::a),u.reverse,z,[]) (s.length+2+(2*u.length+1+(u.length+1))) := by
  have clear (t : Tape) :
      drive distribute (t.length+1) (.clear,protect u.reverse a,t,z,[]) =
        some (.move,protect u.reverse a,[],z,[]) := by
    induction t with
    | nil => rfl
    | cons b t ih => exact ih
  have g : drive distribute (s.length+2) (.next,protect u.reverse a,s,z,[]) =
      some (.move,protect u.reverse a,[],z,[]) := clear s
  have h := distribute_move u.reverse [] a z
  have k := distribute_count u [] (false::a) z
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h k
  exact stops_after g (stops_after h k)

#print axioms distribute_finish
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def distributeCost (s n : ℕ) :=
  2*s+1+(n*(4*s+5)+(s+2+(2*n+1+(n+1))))

theorem distribute_run (s a u : Tape) :
    Stops distribute (.load,a,[],[],protect s.reverse u)
      (.done,unary u.length ++ (false::a),u.reverse,copiedStreams s u.length [],[])
      (distributeCost s.length u.length) := by
  have h := distribute_load s.reverse [] a [] u
  have g := distribute_all s a [] u []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h g
  exact stops_after h (stops_after g (distribute_finish s a _ u))

#print axioms distribute_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem distribute_mask (x a z : Tape) :
    Stops repeatTable (.again,unary x.length ++ (false::a),x.reverse,z,[])
      (.done,a,[false],z,repeatedMask false x x.length [])
      (x.length*(4*x.length+3)+(x.length+2)) := by
  have clear (t v : Tape) : Stops repeatTable (.clear,a,t,z,v) (.done,a,[false],z,v) (t.length+1) := by
    induction t with
    | nil => exact ⟨rfl,rfl⟩
    | cons b t ih => exact ⟨ih.1,rfl⟩
  let v := repeatedMask false x x.length []
  have d : Stops repeatTable (.again,false::a,x.reverse,z,v) (.done,a,[false],z,v)
      (x.reverse.length+2) := ⟨(clear x.reverse v).1,rfl⟩
  rw [List.length_reverse] at d
  exact stops_after (repeat_many x.length x a z []) d

#print axioms distribute_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
