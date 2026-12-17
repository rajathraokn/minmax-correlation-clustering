import CorrelationClustering.AstraDeviceSpool

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def spoolChunk (x t z : Tape) :=
  protect (t ++ (false::protect (false::x) [])).reverse (protect x z)

theorem spool_one (x a t z u : Tape) :
    drive spool (7*x.length+4*t.length+11) (.lead,a,t,z,protect x.reverse u) =
      some (.again,a,t,spoolChunk x t z,u) := by
  have start : drive spool 1 (.lead,a,t,z,protect x.reverse u) =
      some (.store,protect [] a,t,protect [] z,protect x.reverse u) := rfl
  have b := spool_store x.reverse [] a t z u
  have c := spool_raw [] (protect x a) t (protect x z) u
  have d := spool_back t.reverse (protect x a) [] t.reverse (protect x z) u
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at b c d
  rw [show 7*x.length+4*t.length+11 =
    1+((3*x.length+1)+((2*t.length+1)+((2*t.length+6)+(4*x.length+2)))) by omega,
    drive_join _ start,drive_join _ b,drive_join _ c,drive_join _ d]
  unfold spoolChunk
  rw [show protect (false::x) [] = true::false::protect x [] by rfl]
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
  exact spool_key x a t (false::true::false::t.reverse) (protect x z) u

#print axioms spool_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def spoolList (P : Finset (Fin n)) (t : Tape) : List (Fin n) → Tape → Tape
  | [], z => z
  | c::cs, z => spoolList P t cs
    (spoolChunk (wordBits (some c)) t (decide (c ∈ P)::z))

theorem spool_list (P : Finset (Fin n)) (cs : List (Fin n)) (a t z u : Tape) :
    drive spool (cs.length*(7*labelWidth n+4*t.length+13))
      (.again,protect (cs.map fun c => decide (c ∈ P)) a,t,z,candidates cs u) =
      some (.again,protect [] a,t,spoolList P t cs z,u) := by
  induction cs generalizing z with
  | nil => simp only [List.length_nil,Nat.zero_mul]; rfl
  | cons c cs ih =>
    let x := wordBits (some c)
    let w := decide (c ∈ P)::z
    let l := protect (cs.map fun v => decide (v ∈ P)) a
    have beginRow : drive spool 2
        (.again,protect ((c::cs).map fun v => decide (v ∈ P)) a,t,z,candidates (c::cs) u) =
        some (.lead,l,t,w,protect x.reverse (candidates cs u)) := rfl
    have g := spool_one x l t w (candidates cs u)
    rw [show x.length = labelWidth n from field_length _ _] at g
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,
      show 7*labelWidth n+4*t.length+13+cs.length*(7*labelWidth n+4*t.length+13) =
        2+((7*labelWidth n+4*t.length+11)+cs.length*(7*labelWidth n+4*t.length+13)) by omega,
      drive_join _ beginRow,drive_join _ g]
    exact ih _

#print axioms spool_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem spool_clear (a t z u : Tape) :
    Stops spool (.again,protect [] a,t,z,u) (.done,a,[],z,u) (t.length+2) := by
  have drop (x : Tape) : Stops spool (.clear,a,x,z,u) (.done,a,[],z,u) (x.length+1) := by
    induction x with
    | nil => exact ⟨rfl,rfl⟩
    | cons b x ih => exact ⟨ih.1,rfl⟩
  exact ⟨(drop t).1,rfl⟩

#print axioms spool_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def spoolCost (n w l : ℕ) := 9*w+5*l+15+n*(7*w+4*l+13)

def spoolOut (P : Finset (Fin n)) (c : Fin n) (t : Tape) :=
  spoolList P t (List.finRange n) (spoolChunk (wordBits (some c)) t [])

theorem spool_run (P : Finset (Fin n)) (c : Fin n) (a t u : Tape) :
    Stops spool (.start,protect (packedMask P) a,t,wordBits (some c),candidates (List.finRange n) u)
      (.done,a,[],spoolOut P c t,u) (spoolCost n (labelWidth n) t.length) := by
  let x := wordBits (some c)
  let v := candidates (List.finRange n) u
  let l := protect (packedMask P) a
  have first : drive spool 1 (.start,l,t,x,v) = some (.rev,l,t,x,protect [] v) := rfl
  have g := spool_target x l t [] v
  have h := spool_one x l t [] v
  have d := spool_list P (List.finRange n) a t (spoolChunk x t []) u
  have eq : packedMask P = (List.finRange n).map fun j => decide (j ∈ P) := by
    apply List.map_congr_left
    intro i _
    exact Bool.eq_iff_iff.mpr ((maskBit_iff P i).trans decide_eq_true_iff.symm)
  rw [← eq,List.length_finRange] at d
  simp only [List.append_nil,show x.length = labelWidth n from field_length _ _] at g h
  rw [show spoolCost n (labelWidth n) t.length = 1+((2*labelWidth n+1)+
    ((7*labelWidth n+4*t.length+11)+(n*(7*labelWidth n+4*t.length+13)+(t.length+2))))
    by unfold spoolCost; omega]
  exact stops_after first (stops_after g (stops_after h (stops_after d (spool_clear a t _ u))))

#print axioms spool_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
