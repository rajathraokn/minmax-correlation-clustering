import CorrelationClustering.AstraDeviceClassFan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem class_fan_one (x a t z v : Tape) :
    drive classFan (6*x.length+4) (.again,true::a,t,protect x z,v) =
      some (.again,a,true::protect (unary x.length) t,protect x z,protect x v) := by
  have r := class_fan_read x (false::a) (false::t) z (false::v)
  rw [pushChunk,← tagged_protect] at r
  have g := class_fan_emit x.reverse a (false::t) (false::z) (false::v)
  simp only [List.length_reverse,pushChunk,List.reverse_reverse,unary,List.reverse_replicate,
    ← tagged_protect] at g
  rw [show 6*x.length+4 = (3*x.length+1+(3*x.length+1))+2 by omega]
  exact (drive_join _ r _).trans g

#print axioms class_fan_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def classFanCost (m n : ℕ) := m*(6*n+4)+(2*n+2)

theorem class_fan_run (m : ℕ) (x t z v : Tape) :
    Stops classFan (.again,unary m ++ [false],t,protect x z,v)
      (.done,false::unary x.length,repeatedMask true (unary x.length) m t,z,
        repeatedMask false x m v) (classFanCost m x.length) := by
  unfold classFanCost
  induction m generalizing t v with
  | zero =>
    have h := class_fan_clear x [] t z v
    rw [List.append_nil] at h
    rw [Nat.zero_mul,Nat.zero_add]
    exact ⟨h.1,rfl⟩
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm (m*_ ),Nat.add_assoc]
    exact stops_after (class_fan_one x (unary m ++ [false]) t z v) (ih _ _)

#print axioms class_fan_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
