import CorrelationClustering.AstraDeviceEchoRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem echo_count (k : ℕ) (a t z v : Tape) :
    drive echoTable (k+1) (.count,a,t,z,unary k ++ false::v) =
      some (.done,unary k ++ a,t,true::z,v) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have e : unary (k+1) ++ a = unary k ++ true::a := by
      rw [show unary (k+1) = unary k ++ [true] from List.replicate_add ..,
        List.append_assoc,List.singleton_append]
    rw [e]
    exact ih (true::a)

def echoTime (n c : ℕ) := n*(2*echoPass n c+4)+n+3

def echoInput (cs : List (Fin n)) (a t z v : Tape) : Four Tape :=
  (writtenIds cs (false::a),t,unary n ++ false::z,v)

theorem echo_run (cs : List (Fin n)) (a t z v : Tape) :
    Stops echoTable (.start,echoInput cs a t z v)
      (.done,bookInput cs a (echoRows cs n t) z v) (echoTime n cs.length) := by
  have g := echo_rows cs n a t (false::z) (false::v)
  have h := echo_count n (false::writtenIds cs (false::a)) (echoRows cs n t) z v
  refine ⟨?_,rfl⟩
  rw [echoTime,show n*(2*echoPass n cs.length+4)+n+3 =
    n*(2*echoPass n cs.length+4)+(n+1+1)+1 by omega]
  exact (drive_join echoTable g _).trans h

theorem echo_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) (t : Tape) :
    rightRows (gridAddr get S m u k) t = echoRows (gridCenters get S m u k) n t := by
  have cell (cs : List (Fin n)) (i : Fin n) (j : ℕ) (v : Tape) :
      rightCells (cs.map (addrAt get j u i)) v = echoLine cs v := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons,addrAt,rightCells,echoLine] at *; rw [ih]
  have rows (xs cs : List (Fin n)) (j : ℕ) :
      rightRows (xs.map fun i => cs.map (addrAt get j u i)) t = echoRows cs xs.length t := by
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [List.map_cons,rightRows,cell,ih,List.length_cons,echoRows]
  unfold gridAddr
  dsimp only
  rw [rows,List.length_finRange]

#print axioms echo_count
#print axioms echo_run
#print axioms echo_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
