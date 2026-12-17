import CorrelationClustering.AstraDeviceRepack

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def readLayout := seqTable middlePair router (fun _ => (Leg.parkKey,Shift.begin))

def readCost (t w u : ℕ) := 7*t+18*w+5*u+23

theorem reach_label (p t x u : Tape) :
    Stops readLayout (.inl (.inl .start),p,t,x,u)
      (.inr (.done,.begin),protect x p,protect t t,false::protect x [],false::protect u [])
      (readCost t.length x.length u.length) := by
  have f := twin_run false p t x u
  have g := twin_run true p x (protect t t) u
  have h := seq_stops (q := twin true) (fun _ => TwinPC.start) f g
  rw [show readCost t.length x.length u.length = (7*t.length+4+1+(7*x.length+4))+1+
    (11*x.length+5*u.length+13) by unfold readCost; omega]
  exact seq_stops (q := router) (fun _ => (Leg.parkKey,Shift.begin))
    h (route_read p (protect t t) x u)

#print axioms reach_label
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def readFirst := seqTable readLayout (guardTable readRow) (fun _ => Guard.start ReadPhase.find)

theorem read_first (p t x u y : Tape) {k : ℕ}
    (read : Stops readRow (.find,x,t,[],[]) (.done,y,t,[],[]) k) :
    Stops readFirst (.inl (.inl (.inl .start)),p,t,x,u)
      (.inr (.done .done),protect y p,protect t t,false::protect x [],false::protect u [])
      (readCost t.length x.length u.length + 1 + (5*k+2)) := by
  have h := boxed_stops (p,t,protect x [],protect u []) read
  exact seq_stops (q := guardTable readRow) (fun _ => Guard.start ReadPhase.find)
    (reach_label p t x u) h

#print axioms read_first
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def popEmptyPair : Table Bool
  | false, _ => some (true,.stay,.stay,.pop,.pop)
  | true, _ => none

def stash := seqTable popEmptyPair router (fun _ => (Leg.parkLabel,Shift.begin))

theorem stash_label (y p t x u : Tape) :
    Stops stash (.inl false,protect y p,t,false::x,false::u)
      (.inr (.done,.begin),protect p (protect y []),t,x,u) (6*y.length+5*p.length+10) := by
  have pop : Stops popEmptyPair (false,protect y p,t,false::x,false::u)
      (true,protect y p,t,x,u) 1 := ⟨rfl,rfl⟩
  rw [show 6*y.length+5*p.length+10 = 1+1+(6*y.length+5*p.length+8) by omega]
  exact seq_stops (q := router) (fun _ => (Leg.parkLabel,Shift.begin))
    pop (route_label y p t x u)

#print axioms stash_label
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def readAndSave := seqTable readFirst stash (fun _ => Sum.inl false)
def queryEntry := seqTable readAndSave (guardTable plainClass)
  (fun _ => Guard.start (Sum.inl (Sum.inl MaskPC.start)))

def queryCost (n t w m j k : ℕ) :=
  readCost t w m + 1 + (5*j+2) + 1 + (6*w+5*n+10) + 1 + (5*k+2)

/-- A single finite program first looks up the centre, then saves that
word underneath the class scan, preserving both results at its halt. -/
theorem query_run (p t x u y : Tape) {j k : ℕ} (size : y.length = x.length)
    (read : Stops readRow (.find,x,t,[],[]) (.done,y,t,[],[]) j)
    {d : Config (Sum MakePC BranchPC)}
    (scan : Stops plainClass (.inl (.inl .start),p,t,x,u) d k) :
    Stops queryEntry (.inl (.inl (.inl (.inl (.inl .start)))),p,t,x,u)
      (liftCfg Sum.inr (finished (protect y [],t,[],[]) d))
      (queryCost p.length t.length x.length u.length j k) := by
  have a := read_first p t x u y read
  have b := stash_label y p (protect t t) (protect x []) (protect u [])
  rw [size] at b
  have c := seq_stops (q := stash) (fun _ => Sum.inl false) a b
  exact seq_stops (q := guardTable plainClass)
    (fun _ => Guard.start (Sum.inl (Sum.inl MaskPC.start))) c
    (boxed_stops (protect y [],t,[],[]) scan)

#print axioms query_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
