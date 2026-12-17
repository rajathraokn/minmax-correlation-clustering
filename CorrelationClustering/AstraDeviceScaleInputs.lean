import CorrelationClustering.AstraDeviceScaleStream

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def gridQueries (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :=
  let xs := List.finRange n
  let T := (enumerate xs S).toFinset
  let a := meterScan (indexedScore xs get T T u k m) (ticks m)
  let j := a.1.1.1.getD 0
  let cs := gridCenters get S m u k
  pickQueries get cs j xs.reverse (flagQueries get cs j xs)

theorem grid_queries (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    (gridQueries get S m u k).map (radiusBit u) =
      pickFeed (gridPick get S m u k).2 (flagStream (gridFlags get S m u k) []) := by
  unfold gridQueries
  dsimp only
  rw [pick_queries,flag_queries]
  rfl

theorem grid_query_count (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    (gridQueries get S m u k).length = n*(4*S.card+4)+2 := by
  have len (xs : List Tape) (a : Tape) (h : ∀ b ∈ xs, b.length = S.card+1) :
      (pickFeed xs a).length = xs.length*(S.card+2)+1+a.length := by
    induction xs with
    | nil => simp [pickFeed,Nat.add_comm]
    | cons b xs ih =>
      rw [pickFeed,List.length_cons,List.length_append,h _ List.mem_cons_self,
        ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)),List.length_cons]
      ring
  obtain ⟨eq,num,_⟩ := grid_book get S m u k
  have size : (gridPick get S m u k).1.length = S.card+1 := by
    rw [← (grid_centers get S m u k).2]
    simp only [centerBook,List.length_append,List.length_map,(grid_centers get S m u k).1]
    rfl
  rw [← List.length_map (f := radiusBit u),grid_queries,len _ _ (fun b hb => (eq b hb).trans size),
    num,flag_length,List.length_nil]
  ring

theorem written_tail (cs : List (Fin n)) (a t : Tape) :
    writtenIds cs (a ++ t) = writtenIds cs a ++ t := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    rw [writtenIds,writtenIds,← ih]
    simp only [protect,List.append_assoc]

def thresholdInput (cs : List (Fin n)) (qs : List RadiusQuery) (d : ℕ) (t z v : Tape) :=
  radiiInput qs d (writtenIds cs [false]) [] t (unary n ++ false::z) v

def thresholdTime (n c : ℕ) (qs : List RadiusQuery) (d : ℕ) :=
  radiiTime qs d (c*(2*labelWidth n+1)+1)

theorem threshold_input (cs : List (Fin n)) (qs : List RadiusQuery) (d : ℕ) (t z v : Tape) :
    Stops radiiTable (.inl .next,thresholdInput cs qs d t z v)
      (.inr .done,echoInput cs (qs.map (radiusBit d)) t z v) (thresholdTime n cs.length qs d) := by
  have g := radii_run qs d (writtenIds cs [false]) [] t (unary n ++ false::z) v
  rw [written_length,List.append_nil,← written_tail] at g
  exact g

#print axioms grid_queries
#print axioms grid_query_count
#print axioms written_tail
#print axioms threshold_input
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
