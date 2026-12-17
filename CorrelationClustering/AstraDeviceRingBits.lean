import CorrelationClustering.AstraDeviceRingRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def ringCells : List (Bool × Bool) → Tape → Tape
  | [], t => false::t
  | (u,v)::xs, t => true::u::v::ringCells xs t

def ringBits : List RingRow → Tape → Tape
  | [], t => false::t
  | (b,xs)::rs, t => true::b::ringCells xs (ringBits rs t)

def ringInput (rs : List RingRow) (t z v : Tape) : Four Tape := (ringBits rs [],t,z,v)

def ringBundle (read : Query (Fin n)) (B r Z L : ℕ) (ds : List (Finset (Fin n)))
    (ps : List (GridPass n)) (rs : List RingRow) (x z v : Tape) :=
  ringInput rs (suffixRest read B r Z L ds) z (protect x (protect (passRaw ps).reverse v))

theorem ring_cells (xs : List (Bool × Bool)) (t : Tape) :
    (ringCells xs t).length = 3*xs.length+1+t.length := by
  induction xs with
  | nil => simp [ringCells,Nat.add_comm]
  | cons p xs ih =>
    simp only [ringCells,List.length_cons,ih]
    omega

def ringCount (rs : List RingRow) := (rs.map fun r => r.2.length).sum

theorem ring_bits (rs : List RingRow) (t : Tape) :
    (ringBits rs t).length = 3*(rs.length+ringCount rs)+1+t.length := by
  induction rs with
  | nil => simp [ringBits,ringCount,Nat.add_comm]
  | cons r rs ih =>
    simp only [ringBits,List.length_cons,ring_cells,ih]
    simp only [ringCount,List.map_cons,List.sum_cons]
    omega

theorem grid_count (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    let rs := gridTests get S m u k
    ringCount rs ≤ n*(n+n) := by
  intro rs
  obtain ⟨len,le⟩ := grid_size get S m u k
  exact (sum_le_length rs (fun x => x.2.length) (n+n) le).trans (by rw [show rs.length = n from len])

#print axioms ring_cells
#print axioms ring_bits
#print axioms grid_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
