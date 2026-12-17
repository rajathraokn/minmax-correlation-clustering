import CorrelationClustering.AstraDevicePeelFeed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def startMatrix (n : ℕ) (xs : List Tape) (M p y t v : Tape) : Four Tape :=
  (protect (unary n) [],protect y.reverse (protect M (rawFeed xs.reverse t)),[],protect p v)

def stageMatrix := seqTable (seqTable parentWidth streamLight (fun _ => .inl .start))
  peelBoth (fun _ => .inl (.scan .job))

theorem stage_matrix (n : ℕ) (xs : List Tape) (M p y t v : Tape) :
    let a := protect (unary n) []
    let ds := matrixRows xs M
    let z := protect (y ++ wordBits (n := n) none) []
    let mid := (protect p []).reverse ++ (protect ds []).reverse
    ∃ i ≤ 14*n+30+3*y.length+3*M.length+8*ds.length+4*p.length,
      Stops stageMatrix (.inl (.inl (.inl .start)),startMatrix n xs M p y t v)
        (.inr (.inr .done),protect M.reverse a,t,protect mid z,v) i := by
  intro a ds z mid
  obtain ⟨i,hi,h⟩ := parent_width n y (protect M (rawFeed xs.reverse t)) p v
  obtain ⟨j,hj,g⟩ := stream_matrix xs M a t (protect [] z) (protect p v)
  have first := seq_stops (q := streamLight) (fun _ => .inl .start) h g
  have r := peel_both xs M p (protect M.reverse a) t z v
  have run := seq_stops (q := peelBoth) (fun _ => .inl (.scan .job)) first r
  have le : xs.length ≤ ds.length := (matrix_fee_bound xs M).2
  change j ≤ 3*M.length+4+3*ds.length at hj
  refine ⟨_,?_,run⟩
  unfold ds at *
  omega

def childTableAt (read : Query (Fin n)) (B r L : ℕ) (S : Finset (Fin n)) :=
  rawTable (siblingGrid read B r L L S).1.1.val

theorem child_matrix_rows (read : Query (Fin n)) (B r L : ℕ) (ds : List (Finset (Fin n))) (z : Tape) :
    matrixRows (ds.map (childTableAt read B r L)) (matrixInput read) =
      (siblingFeed (siblingArgs read B r L L) ds z).2.2.2 := by
  induction ds with
  | nil => rfl
  | cons S ds ih =>
    simp only [matrixRows,siblingFeed,List.map_cons,seriesAux] at ih ⊢
    rw [ih]
    rfl

inductive MovePC where
  | start | left (tag : Bool) | send | right (tag : Bool) | get | done
  deriving Fintype

def moveMatrix : Table MovePC
  | .start,_ => some (.left false,.stay,.push false,.stay,.stay)
  | .left f,(some b,_,_,_) =>
    some (if b then .send else .right false,.pop,if f then .push true else .stay,.stay,.stay)
  | .send,(some b,_,_,_) => some (.left true,.pop,.push b,.stay,.stay)
  | .right f,(_,some b,_,_) =>
    some (if b then .get else .done,.stay,.pop,if f then .push true else .stay,.stay)
  | .get,(_,some b,_,_) => some (.right true,.stay,.pop,.push b,.stay)
  | _,_ => none

theorem move_left (x y a t z v w : Tape) (f : Bool) (e : (if f then true::w else w) = protect y t) :
    drive moveMatrix (2*x.length+1) (.left f,protect x a,w,z,v) =
      some (.right false,a,protect (x.reverse++y) t,z,v) := by
  induction x generalizing y w f with
  | nil =>
    rw [List.reverse_nil,List.nil_append,← e]
    cases f <;> rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    cases f <;> exact ih (b::y) _ true (congrArg (fun r : Tape => true::b::r) e)

theorem move_right (x y a t z v w : Tape) (f : Bool) (e : (if f then true::w else w) = protect y z) :
    drive moveMatrix (2*x.length+1) (.right f,a,protect x t,w,v) =
      some (.done,a,t,protect (x.reverse++y) z,v) := by
  induction x generalizing y w f with
  | nil =>
    rw [List.reverse_nil,List.nil_append,← e]
    cases f <;> rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    cases f <;> exact ih (b::y) _ true (congrArg (fun r : Tape => true::b::r) e)

theorem move_matrix (x y a t z v : Tape) :
    Stops moveMatrix (.start,protect x a,t,protect y z,v)
      (.done,a,t,protect (x++y) z,v) (4*x.length+3) := by
  have h := move_left x [] a t (protect y z) v (protect [] t) false rfl
  have g := move_right x.reverse y a t z v (protect y z) false rfl
  rw [List.append_nil] at h
  rw [List.length_reverse,List.reverse_reverse] at g
  refine ⟨?_,rfl⟩
  rw [show 4*x.length+3 = 2*x.length+1+(2*x.length+1)+1 by omega,drive]
  change drive moveMatrix _ (.left false,protect x a,protect [] t,protect y z,v) = _
  rw [drive_join _ h]
  exact g

#print axioms stage_matrix
#print axioms child_matrix_rows
#print axioms move_left
#print axioms move_right
#print axioms move_matrix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
