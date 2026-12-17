import CorrelationClustering.AstraDeviceGather

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q] (p : Table Q) (q : Q)

def gatherArgs (s : Four Tape) (k : Bool) (x y z u : Tape) : Four Tape :=
  (true :: protect s.1 x,y,protect s.2.1.reverse (protect s.2.2.1 (k::z)),protect s.2.2.2 u)

theorem gather_start (s : Four Tape) (k : Bool) (x y z u : Tape) :
    drive (gather p q) (3*s.2.1.length+2) (.inr .next,gatherArgs s k x y z u) =
      some (liftCfg Sum.inl (boxed (x,y,k::z,u) (q,s))) := by
  obtain ⟨i,j,l,m⟩ := s
  have a := gather_pour p q true (protect i x) (protect l (k::z)) j.reverse [] y (protect m u)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at a
  change drive (gather p q) (3*j.length+1)
    (.inr (.pour true),protect i x,protect [] y,protect j.reverse (protect l (k::z)),protect m u) = _
  rw [drive_join _ a]
  rfl

#print axioms gather_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q] (p : Table Q) (q : Q)

theorem gather_end (r : Q) (k : Bool) (x y z u a b : Tape) :
    drive (gather p q) (5*(a.length+b.length)+6)
      (liftCfg Sum.inl (finished (x,y,k::z,u) (r,a,b,[],[]))) =
      some (.inr .next,x,(if k then true :: (a ++ b ++ y) else y),z,u) := by
  have l := gather_left p q k a (protect b y) x [] z u
  have g := gather_right p q k x b y a.reverse z u
  have d := gather_drain p q k x y (b.reverse ++ a.reverse) z u
  simp only [List.append_nil] at l
  simp only [List.length_append,List.length_reverse,List.reverse_append,List.reverse_reverse] at d
  have enter : drive (gather p q) 3
      (liftCfg Sum.inl (finished (x,y,k::z,u) (r,a,b,[],[]))) =
      some (.inr (.left k),protect a x,protect b y,protect [] z,u) := rfl
  rw [show 5*(a.length+b.length)+6 =
    3+((3*a.length+1)+((3*b.length+1)+(2*(b.length+a.length)+1))) by omega,
    drive_join _ enter,drive_join _ l,drive_join _ g]
  exact d

#print axioms gather_end
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q] (p : Table Q) (q : Q)

def gatherCost (s : Four Tape) (i : ℕ) (a b : Tape) :=
  3*s.2.1.length+5*i+5*(a.length+b.length)+10

theorem gather_call {r : Q} {s : Four Tape} {a b : Tape} {i : ℕ}
    (h : Stops p (q,s) (r,a,b,[],[]) i) (k : Bool) (x y z u : Tape) :
    drive (gather p q) (gatherCost s i a b) (.inr .next,gatherArgs s k x y z u) =
      some (.inr .next,x,(if k then true :: (a ++ b ++ y) else y),z,u) := by
  have l := gather_start p q s k x y z u
  have f := lift_steps _ _ _ (gather_lift p q) (boxed_stops (x,y,k::z,u) h).1
  unfold gatherCost
  rw [show 3*s.2.1.length+5*i+5*(a.length+b.length)+10 =
    (3*s.2.1.length+2)+((5*i+2)+(5*(a.length+b.length)+6)) by omega,
    drive_join _ l,drive_join _ f]
  exact gather_end p q r k x y z u a b

#print axioms gather_call
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q] (p : Table Q) (q : Q)

def lastArgs (s : Four Tape) (t : Tape) : Four Tape :=
  (false :: protect s.1 [],t,protect s.2.1.reverse (protect s.2.2.1 []),protect s.2.2.2 [])

theorem gather_finish (s : Four Tape) (t : Tape) :
    Stops (gather p q) (.inr .next,lastArgs s t)
      (.inr .done,(boxed ([],t,[],[]) (q,s)).2) (3*s.2.1.length+2) := by
  obtain ⟨i,j,l,m⟩ := s
  have a := gather_pour p q false (protect i []) (protect l []) j.reverse [] t (protect m [])
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at a
  refine ⟨?_,rfl⟩
  change drive (gather p q) (3*j.length+1)
    (.inr (.pour false),protect i [],protect [] t,protect j.reverse (protect l []),protect m []) = _
  rw [drive_join _ a]
  rfl

#print axioms gather_finish
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
