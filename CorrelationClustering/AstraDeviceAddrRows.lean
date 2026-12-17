import CorrelationClustering.AstraDeviceAddrPair

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def addrResults (rs : List (List (AddrCell n))) := rs.map (List.map cellResult)

def leftRows : List (List (AddrCell n)) → Tape → Tape
  | [],a => false::a
  | xs::rs,a => true::leftCells xs (leftRows rs a)

def rightRows : List (List (AddrCell n)) → Tape → Tape
  | [],t => t
  | xs::rs,t => rightCells xs (rightRows rs t)

def addrUnit (n : ℕ) := 2*labelWidth n+4

theorem addr_cells (xs : List (AddrCell n)) (m : Bool) (b : Option Bool) (a t z v : Tape) :
    let row := probeLine (xs.map cellResult)
    let member := m || row.1
    let bad := b.getD (ringHit row.2)
    drive scanAddr (addrUnit n*xs.length+2) (.cell m b,leftCells xs a,rightCells xs t,z,v) =
      some (.rows,a,t,true::member::z,true::(member && bad)::v) := by
  induction xs generalizing m b with
  | nil => rw [List.length_nil,mul_zero]; cases m <;> rfl
  | cons p xs ih =>
    obtain ⟨x,y,o,i⟩ := p
    let e := decide (x = y)
    let row := probeLine (xs.map cellResult)
    have mem : (m || (probeLine ((e,o,i)::xs.map cellResult)).1) = ((m || e) || row.1) := by
      change (m || (e || row.1)) = _
      exact (Bool.or_assoc ..).symm
    have hit : b.getD (ringHit (probeLine ((e,o,i)::xs.map cellResult)).2) =
        (latch b o (o && !i)).getD (ringHit row.2) := by
      cases b <;> cases o <;> rfl
    have g := addr_pair x y m b (o::i::leftCells xs a) (rightCells xs t) z v
    have step : drive scanAddr (addrUnit n*xs.length+2+1+1)
        (.outer (m || e) b,o::i::leftCells xs a,rightCells xs t,z,v) =
        some (.rows,a,t,true::((m || e) || row.1)::z,
          true::(((m || e) || row.1) && (latch b o (o && !i)).getD (ringHit row.2))::v) :=
      ih (m || e) (latch b o (o && !i))
    dsimp only [List.map_cons,cellResult]
    rw [mem,hit,List.length_cons,Nat.mul_succ,show addrUnit n*xs.length+addrUnit n+2 =
      (2*labelWidth n+1+(addrUnit n*xs.length+2+1+1))+1 by unfold addrUnit; omega]
    exact (drive_join scanAddr g _).trans step

theorem addr_rows (rs : List (List (AddrCell n))) (ys ws a t z v : Tape) :
    let rows := (addrResults rs).map probeLine
    drive scanAddr (3*rs.length+addrUnit n*probeCount (addrResults rs)+1)
      (.rows,leftRows rs a,rightRows rs t,protect ys z,protect ws v) =
      some (.done,a,t,protect ((rows.map Prod.fst).reverse ++ ys) z,
        protect ((rows.map ringFlag).reverse ++ ws) v) := by
  induction rs generalizing ys ws with
  | nil => simp [addrResults,probeCount]; rfl
  | cons xs rs ih =>
    have h := addr_cells xs false none (leftRows rs a) (rightRows rs t) (protect ys z) (protect ws v)
    dsimp only at h
    rw [Bool.false_or,Option.getD_none] at h
    let row := probeLine (xs.map cellResult)
    have eq : probeCount (addrResults (xs::rs)) = xs.length+probeCount (addrResults rs) := by
      simp only [probeCount,addrResults,List.map_cons,List.sum_cons,List.length_map]
    rw [eq,List.length_cons,Nat.mul_add (addrUnit n),show
      3*(rs.length+1)+(addrUnit n*xs.length+addrUnit n*probeCount (addrResults rs))+1 =
      (addrUnit n*xs.length+2+(3*rs.length+addrUnit n*probeCount (addrResults rs)+1))+1 by omega]
    simp only [addrResults,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (drive_join scanAddr h _).trans (ih (row.1::ys) (ringFlag row::ws))

theorem scan_addr (rs : List (List (AddrCell n))) (a t z v : Tape) :
    let rows := (addrResults rs).map probeLine
    Stops scanAddr (.start,leftRows rs a,rightRows rs t,z,v)
      (.done,a,t,protect (rows.map Prod.fst).reverse z,protect (rows.map ringFlag).reverse v)
      (3*rs.length+addrUnit n*probeCount (addrResults rs)+2) := by
  have h := addr_rows rs [] [] a t z v
  dsimp only at h
  rw [List.append_nil,List.append_nil] at h
  exact ⟨h,rfl⟩

#print axioms addr_cells
#print axioms addr_rows
#print axioms scan_addr
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
