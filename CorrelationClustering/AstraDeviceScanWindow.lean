import CorrelationClustering.AstraDeviceProbeLine

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def probeCells : List QueryCell → Tape → Tape
  | [],t => false::t
  | (e,o,i)::xs,t => true::e::o::i::probeCells xs t

def probeTape : List (List QueryCell) → Tape → Tape
  | [],t => false::t
  | xs::rs,t => true::probeCells xs (probeTape rs t)

inductive WindowPC where
  | start | rows | cell (m : Bool) (b : Option Bool)
  | eq (m : Bool) (b : Option Bool) | outer (m : Bool) (b : Option Bool)
  | inner (m : Bool) (b : Option Bool) (o : Bool)
  | mark | done
  deriving Fintype

/-- Membership accumulates throughout the scan, even after a decisive outer hit. -/
def scanWindow : Table WindowPC
  | .start,_ => some (.rows,.stay,.stay,.push false,.push false)
  | .rows,(some true,_,_,_) => some (.cell false none,.pop,.stay,.stay,.stay)
  | .rows,(some false,_,_,_) => some (.done,.pop,.stay,.stay,.stay)
  | .cell m b,(some true,_,_,_) => some (.eq m b,.pop,.stay,.stay,.stay)
  | .eq m b,(some e,_,_,_) => some (.outer (m || e) b,.pop,.stay,.stay,.stay)
  | .outer m b,(some o,_,_,_) => some (.inner m b o,.pop,.stay,.stay,.stay)
  | .inner m b o,(some i,_,_,_) => some (.cell m (latch b o (o && !i)),.pop,.stay,.stay,.stay)
  | .cell m b,(some false,_,_,_) =>
    some (.mark,.pop,.stay,.push m,.push (m && b.getD false))
  | .mark,_ => some (.rows,.stay,.stay,.push true,.push true)
  | _,_ => none

theorem window_cells (xs : List QueryCell) (m : Bool) (b : Option Bool) (a t z v : Tape) :
    let member := m || (probeLine xs).1
    let bad := b.getD (ringHit (probeLine xs).2)
    drive scanWindow (4*xs.length+2) (.cell m b,probeCells xs a,t,z,v) =
      some (.rows,a,t,true::member::z,true::(member && bad)::v) := by
  induction xs generalizing m b with
  | nil => cases m <;> rfl
  | cons p xs ih =>
    obtain ⟨e,o,i⟩ := p
    have mem : (m || (probeLine ((e,o,i)::xs)).1) = ((m || e) || (probeLine xs).1) := by
      cases m <;> cases e <;> rfl
    have hit : b.getD (ringHit (probeLine ((e,o,i)::xs)).2) =
        (latch b o (o && !i)).getD (ringHit (probeLine xs).2) := by
      cases b <;> cases o <;> rfl
    dsimp only
    rw [mem,hit,List.length_cons,show 4*(xs.length+1)+2 = 4*xs.length+2+1+1+1+1 by omega]
    exact ih _ _

def probeCount (rs : List (List QueryCell)) := (rs.map List.length).sum

theorem window_rows (rs : List (List QueryCell)) (ys ws a t z v : Tape) :
    drive scanWindow (3*rs.length+4*probeCount rs+1)
      (.rows,probeTape rs a,t,protect ys z,protect ws v) =
      some (.done,a,t,protect (((rs.map probeLine).map Prod.fst).reverse ++ ys) z,
        protect (((rs.map probeLine).map ringFlag).reverse ++ ws) v) := by
  induction rs generalizing ys ws with
  | nil => rfl
  | cons xs rs ih =>
    have h := window_cells xs false none (probeTape rs a) t (protect ys z) (protect ws v)
    dsimp only at h
    rw [Bool.false_or,Option.getD_none] at h
    have eq : probeCount (xs::rs) = xs.length+probeCount rs := rfl
    rw [eq,List.length_cons,show 3*(rs.length+1)+4*(xs.length+probeCount rs)+1 =
      (4*xs.length+2+(3*rs.length+4*probeCount rs+1))+1 by omega]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (drive_join scanWindow h _).trans
      (ih ((probeLine xs).1::ys) (ringFlag (probeLine xs)::ws))

theorem scan_window (rs : List (List QueryCell)) (a t z v : Tape) :
    let rows := rs.map probeLine
    Stops scanWindow (.start,probeTape rs a,t,z,v)
      (.done,a,t,protect (rows.map Prod.fst).reverse z,protect (rows.map ringFlag).reverse v)
      (3*rs.length+4*probeCount rs+2) := by
  have h := window_rows rs [] [] a t z v
  rw [List.append_nil,List.append_nil] at h
  exact ⟨h,rfl⟩

#print axioms window_cells
#print axioms window_rows
#print axioms scan_window
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
