import CorrelationClustering.AstraDeviceSerialCarry

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def serialCells : List (AddrCell n) → Tape → Tape
  | [],a => false::a
  | (_,_,o,i)::xs,a => true::o::i::serialCells xs a

def serialRows : List (List (AddrCell n)) → Tape → Tape
  | [],a => false::a
  | xs::rs,a => true::serialCells xs (serialRows rs a)

def serialUnit (n : ℕ) := 6*labelWidth n+5

theorem serial_cells (k : ℕ) (xs : List (AddrCell n)) (ok : ∀ p ∈ xs, p.1.val = k)
    (m : Bool) (b : Option Bool) (a t z v : Tape) :
    let row := probeLine (xs.map cellResult)
    let member := m || row.1
    let bad := b.getD (ringHit row.2)
    let reg := protect (Bits.field (labelWidth n) (k+1)) z
    drive scanSerial (serialUnit n*xs.length+2) (.cell m b,serialCells xs a,rightCells xs t,reg,v) =
      some (.roll (some member),a,t,reg,true::(member && bad)::v) := by
  induction xs generalizing m b with
  | nil => rw [List.length_nil,mul_zero]; cases m <;> rfl
  | cons p xs ih =>
    obtain ⟨x,y,o,i⟩ := p
    have eq : x.val = k := ok _ List.mem_cons_self
    subst k
    let e := decide (x = y)
    let row := probeLine (xs.map cellResult)
    have mem : (m || (probeLine ((e,o,i)::xs.map cellResult)).1) = ((m || e) || row.1) := by
      change (m || (e || row.1)) = _
      exact (Bool.or_assoc ..).symm
    have hit : b.getD (ringHit (probeLine ((e,o,i)::xs.map cellResult)).2) =
        (latch b o (o && !i)).getD (ringHit row.2) := by
      cases b <;> cases o <;> rfl
    have g := serial_pair x y m b (o::i::serialCells xs a) (rightCells xs t) z v
    let reg := protect (wordBits (some x)) z
    have step : drive scanSerial (serialUnit n*xs.length+2+1+1)
        (.outer (m || e) b,o::i::serialCells xs a,rightCells xs t,reg,v) =
        some (.roll (some ((m || e) || row.1)),a,t,reg,
          true::(((m || e) || row.1) && (latch b o (o && !i)).getD (ringHit row.2))::v) :=
      ih (fun p hp => ok p (List.mem_cons_of_mem _ hp)) (m || e) (latch b o (o && !i))
    dsimp only [List.map_cons,cellResult]
    rw [mem,hit,List.length_cons,Nat.mul_succ,show serialUnit n*xs.length+serialUnit n+2 =
      (6*labelWidth n+2+(serialUnit n*xs.length+2+1+1))+1 by unfold serialUnit; omega]
    exact (drive_join scanSerial g _).trans step

def rowSerialCost (n : ℕ) := 6*labelWidth n+9

theorem serial_line (k : ℕ) (xs : List (AddrCell n)) (ok : ∀ p ∈ xs, p.1.val = k)
    (a t z v : Tape) :
    let row := probeLine (xs.map cellResult)
    let w := labelWidth n
    drive scanSerial (rowSerialCost n+serialUnit n*xs.length)
      (.rows,true::serialCells xs a,rightCells xs t,protect (Bits.field w (k+1)) z,v) =
      some (.rows,a,t,protect (Bits.field w (k+1+1)) (true::row.1::z),true::ringFlag row::v) := by
  intro row w
  have g := serial_cells k xs ok false none a t z v
  dsimp only at g
  rw [Bool.false_or,Option.getD_none] at g
  have h := serial_roll (some row.1) w (k+1) a t z (true::ringFlag row::v)
  rw [show rowSerialCost n+serialUnit n*xs.length =
    serialUnit n*xs.length+2+(6*w+4+2)+1 by unfold rowSerialCost w; omega]
  exact (drive_join scanSerial g _).trans h

#print axioms serial_cells
#print axioms serial_line
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
