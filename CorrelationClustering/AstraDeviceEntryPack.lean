import CorrelationClustering.AstraDeviceChildRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def copyCentre := seqTable (twin true) router (fun _ => (Leg.parkKey,Shift.begin))
def packEntry := seqTable copyCentre stash (fun _ => Sum.inl false)

theorem pack_entry (p t x u : Tape) :
    Stops packEntry (.inl (.inl .start),p,t,x,u)
      (.inr (.inr (.done,.begin)),protect p (protect x []),t,protect x [],protect u [])
      (24*x.length+5*p.length+5*u.length+29) := by
  have a := twin_run true p x t u
  have b := route_read p t x u
  have g := seq_stops (q := router) (fun _ => (Leg.parkKey,Shift.begin)) a b
  rw [show 24*x.length+5*p.length+5*u.length+29 =
    7*x.length+4+1+(11*x.length+5*u.length+13)+1+(6*x.length+5*p.length+10) by omega]
  exact seq_stops (q := stash) (fun _ => Sum.inl false) g
    (stash_label x p t (protect x []) (protect u []))

#print axioms pack_entry
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev PackPC := Sum (Sum TwinPC RoutePC) (Sum Bool RoutePC)

def recordInput (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n) :
    Config PackPC :=
  let t := rowInput id none p.1.val.rows []
  (.inl (.inl .start),packedMask p.2,protect t (childPool c tab),wordBits (some c),packedMask U)

theorem child_input (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) (tab : RetainTable n) :
    Stops packEntry (recordInput p U c tab) (.inr (.inr (.done,.begin)),(fullInput p U c tab).2)
      (24*labelWidth n+10*n+29) := by
  let t := rowInput id none p.1.val.rows []
  have h := pack_entry (packedMask p.2) (protect t (childPool c tab)) (wordBits (some c)) (packedMask U)
  rw [show (wordBits (some c)).length = labelWidth n from field_length _ _,
    show (packedMask p.2).length = n by simp [packedMask],
    show (packedMask U).length = n by simp [packedMask],
    show 24*labelWidth n+5*n+5*n+29 = 24*labelWidth n+10*n+29 by omega] at h
  exact h

#print axioms child_input
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_space (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    (tab : RetainTable n) (len : tab.length ≤ n) :
    tapeSize (fullInput p U c tab) ≤ 16*(n+2)^3 := by
  have rows : p.1.val.rows.length = n := p.1.property.trans List.length_finRange
  have hw : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have pool := pool_length c tab
  simp only [tapeSize,fullInput,liftCfg,boxed,zip4,queryInput,poolTail,protect_length,
    rowInput,List.length_append,wire_length,rows,wireSize,List.length_nil,Nat.add_zero,
    wordBits,field_length,packedMask,List.length_map,List.length_finRange]
  let size (w l : ℕ) := 2*n+1+(2*w+1)+(2*(n*(2*w+1)+1+w)+1+l)+(2*w+1)+(2*n+1)
  apply le_trans (b := size (n+1) (n*(2*n+2*(2*n*(2*(n+1)+1)+1+(n+1))+3)+2*(n+1)+5))
  · unfold size
    have cap : (childPool c tab).length ≤ n*(2*n+2*(2*n*(2*(n+1)+1)+1+(n+1))+3)+2*(n+1)+5 := by
      apply pool.trans
      unfold childSpan packedWidth wireSize
      gcongr
    gcongr
  · unfold size
    ring_nf
    omega

#print axioms child_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_time {m k : ℕ} (len : m ≤ n) :
    5*k+5+poolCap n m (3*(n+2)^2+4*k) ≤ 13*k+100*(n+2)^3 := by
  have hw : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold poolCap childSpan packedWidth wireSize childReadCap
  let bill (w : ℕ) := 5*k+5+(n*(2*(2*n+2*(2*n*(2*w+1)+1+w)+3))+
    2*(3*(n+2)^2+4*k)+2+1+(5*((2*n+1)*(4*w+4)+1)+2))
  apply le_trans (b := bill (n+1))
  · unfold bill
    gcongr
  · unfold bill
    ring_nf
    omega

#print axioms child_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
