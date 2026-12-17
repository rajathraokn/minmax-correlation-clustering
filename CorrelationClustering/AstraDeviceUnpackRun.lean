import CorrelationClustering.AstraDeviceUnpackRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def cellTape (key : Tape) (x : ℚ) (v : Tape) :=
  true::protect key (decide (x.num ≤ 0)::
    protect (Bits.field (digits x) x.num.natAbs) (protect (Bits.field (digits x) x.den).reverse v))

def cellReadTime (key : Tape) (x : ℚ) := 2*key.length+6*digits x+6

theorem unpack_cell (key : Tape) (x : ℚ) (a t z v : Tape) :
    drive unpackTable (cellReadTime key x) (.next,a,t,z,cellTape key x v) =
      some (.next,ratioRecord x a,t,z,v) := by
  let s := decide (x.num ≤ 0)
  let w := digits x
  let d := protect (Bits.field w x.den).reverse v
  let data := protect (Bits.field w x.num.natAbs) d
  have g : drive unpackTable (2*w+1) (.num s,false::a,t,z,data) =
      some (.den s,false::a,(Bits.field w x.num.natAbs).reverse ++ t,z,d) := by
    have q := unpack_num s (Bits.field w x.num.natAbs) (false::a) t z d
    rw [field_length] at q
    exact q
  have r : drive unpackTable (4*w)
      (.den s,false::a,(Bits.field w x.num.natAbs).reverse ++ t,z,d) =
      some (.den s,columnTape (ratioColumns x) a,t,z,false::v) := by
    unfold d
    rw [tagged_protect]
    exact unpack_columns s w x.num.natAbs x.den a t z (false::v)
  have last : drive unpackTable (2*w+1+(4*w+2)) (.num s,false::a,t,z,data) =
      some (.next,ratioRecord x a,t,z,v) := by
    rw [drive_join _ g,drive_join _ r]
    rfl
  have keyRun := drive_join _ (unpack_key key a t z (s::data)) (2*w+1+(4*w+2)+1)
  have e : cellReadTime key x = (2*key.length+1 + (2*w+1+(4*w+2)+1))+1 := by
    unfold cellReadTime w
    omega
  rw [e]
  exact keyRun.trans last

#print axioms unpack_cell
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev Cell (n : ℕ) := (Fin n × Fin n) × ℚ × ℕ
def cellKey (p : Cell n) := wordBits (some p.1.1) ++ wordBits (some p.1.2)
def storedRows : MatrixEntries n → Tape
  | [] => [false]
  | p::ps => cellTape (cellKey p) p.2.1 (storedRows ps)
def rowsTime (ps : MatrixEntries n) := (ps.map fun p => cellReadTime (cellKey p) p.2.1).sum

theorem unpack_list (ps : MatrixEntries n) (a t z : Tape) :
    drive unpackTable (rowsTime ps) (.next,a,t,z,storedRows ps) =
      some (.next,ratioRecords (ps.map fun p => p.2.1) a,t,z,[false]) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rw [show rowsTime (p::ps) = cellReadTime (cellKey p) p.2.1 + rowsTime ps by
      simp only [rowsTime,List.map_cons,List.sum_cons],storedRows,
      drive_join _ (unpack_cell _ _ _ _ _ _)]
    exact ih _

#print axioms unpack_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem unpack_run (ps : MatrixEntries n) (a t z : Tape) :
    Stops unpackTable (.start,a,t,z,storedRows ps)
      (.done,ratioRecords (ps.map fun p => p.2.1) (false::a),t,z,[]) (rowsTime ps+2) := by
  refine ⟨?_,rfl⟩
  rw [drive]
  change drive unpackTable (rowsTime ps+1) (.next,false::a,t,z,storedRows ps) = _
  rw [drive_join _ (unpack_list ps (false::a) t z)]
  rfl

#print axioms unpack_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
