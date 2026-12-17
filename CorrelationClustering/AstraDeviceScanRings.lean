import CorrelationClustering.AstraDeviceRingBits

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive RingPC where
  | start | rows | member | test (b : Option Bool)
  | outer (b : Option Bool) | bad (b : Option Bool) (u : Bool) | tag
  | done
  deriving Fintype

def latch (b : Option Bool) (u v : Bool) : Option Bool :=
  if u then some (b.getD v) else b

def scanRings : Table RingPC
  | .start,_ => some (.rows,.stay,.stay,.push false,.push false)
  | .rows,(some false,_,_,_) => some (.done,.pop,.stay,.stay,.stay)
  | .rows,(some true,_,_,_) => some (.member,.pop,.stay,.stay,.stay)
  | .member,(some b,_,_,_) =>
    some (.test (if b then none else some false),.pop,.stay,.push b,.stay)
  | .test b,(some true,_,_,_) => some (.outer b,.pop,.stay,.stay,.stay)
  | .outer b,(some u,_,_,_) => some (.bad b u,.pop,.stay,.stay,.stay)
  | .bad b u,(some v,_,_,_) => some (.test (latch b u v),.pop,.stay,.stay,.stay)
  | .test b,(some false,_,_,_) => some (.tag,.pop,.stay,.push true,.push (b.getD false))
  | .tag,_ => some (.rows,.stay,.stay,.stay,.push true)
  | _,_ => none

theorem scan_cells (xs : List (Bool × Bool)) (b : Option Bool) (a t z v : Tape) :
    drive scanRings (3*xs.length+2) (.test b,ringCells xs a,t,z,v) =
      some (.rows,a,t,true::z,true::b.getD (ringHit xs)::v) := by
  induction xs generalizing b with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨u,w⟩ := p
    have e : (latch b u w).getD (ringHit xs) = b.getD (ringHit ((u,w)::xs)) := by
      cases b <;> cases u <;> rfl
    rw [← e,List.length_cons,show 3*(xs.length+1)+2 = 3*xs.length+2+1+1+1 by omega]
    exact ih _

theorem scan_rows (rs : List RingRow) (ys ws a t z v : Tape) :
    drive scanRings (4*rs.length+3*ringCount rs+1)
      (.rows,ringBits rs a,t,protect ys z,protect ws v) =
      some (.done,a,t,protect ((rs.map Prod.fst).reverse ++ ys) z,
        protect ((rs.map ringFlag).reverse ++ ws) v) := by
  induction rs generalizing ys ws with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨b,xs⟩ := r
    let opt : Option Bool := if b then none else some false
    have e : opt.getD (ringHit xs) = ringFlag (b,xs) := by cases b <;> rfl
    have step := scan_cells xs opt (ringBits rs a) t (b::protect ys z) (protect ws v)
    rw [e] at step
    have eq : ringCount ((b,xs)::rs) = xs.length+ringCount rs := rfl
    rw [eq,List.length_cons,show 4*(rs.length+1)+3*(xs.length+ringCount rs)+1 =
      (3*xs.length+2+(4*rs.length+3*ringCount rs+1))+1+1 by omega]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (drive_join scanRings step _).trans (ih (b::ys) (ringFlag (b,xs)::ws))

theorem scan_rings (rs : List RingRow) (a t z v : Tape) :
    Stops scanRings (.start,ringBits rs a,t,z,v)
      (.done,a,t,protect (rs.map Prod.fst).reverse z,protect (rs.map ringFlag).reverse v)
      (4*rs.length+3*ringCount rs+2) := by
  have h := scan_rows rs [] [] a t z v
  simp only [List.append_nil] at h
  exact ⟨h,rfl⟩

#print axioms scan_cells
#print axioms scan_rows
#print axioms scan_rings
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
