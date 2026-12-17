import CorrelationClustering.AstraDeviceSpreadLoop

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem spread_one (b : Bool) (x a t z v : Tape) :
    drive (spreadLoop b) (6*x.length+4) (.next,spreadPos b a (protect x t) (true::z) v) =
      some (.next,spreadPos b a (protect x t) z (spreadWord b x ++ v)) := by
  have g : drive (spreadLoop b) (3*x.length+1+2) (.next,spreadPos b a (protect x t) (true::z) v) =
      some (.back,spreadPos b a (false::t) (protect x.reverse z) (spreadWord b x ++ v)) := by
    rw [tagged_protect x.reverse]
    cases b <;> exact spread_read _ x a t (false::z) v
  rw [show 6*x.length+4 = 3*x.length+1+2+(3*x.length+1) by omega,drive_join _ g]
  have h (u w : Tape) := spread_back b x.reverse u (false::t) z w
  simp only [List.length_reverse,pushChunk,List.reverse_reverse,← tagged_protect] at h
  cases b <;> exact h _ _

def spreadCopies : ℕ → Tape → Tape
  | 0,_ => []
  | k+1,x => spreadCopies k x ++ x

def spreadTicks (k L : ℕ) := k*(6*L+4)+(2*L+2)

theorem spread_run (b : Bool) (k : ℕ) (x a t z v : Tape) :
    Stops (spreadLoop b)
      (.next,spreadPos b a (protect x t) (unary k ++ false::z) v)
      (.done,spreadPos b a t z (spreadCopies k (spreadWord b x) ++ v))
      (spreadTicks k x.length) := by
  refine ⟨?_,by cases b <;> rfl⟩
  induction k generalizing v with
  | zero =>
    rw [show spreadTicks 0 x.length = 2*x.length+1+1 by simp [spreadTicks,Nat.add_assoc]]
    cases b <;> exact spread_clear _ x _ _ _ _
  | succ k ih =>
    rw [show unary (k+1) = true::unary k by simp [unary,List.replicate_succ],
      List.cons_append,show spreadTicks (k+1) x.length = 6*x.length+4+spreadTicks k x.length by
        unfold spreadTicks; ring,
      drive_join _ (spread_one ..),spreadCopies,List.append_assoc]
    exact ih _

#print axioms spread_one
#print axioms spread_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
