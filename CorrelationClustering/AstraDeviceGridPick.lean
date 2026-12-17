import CorrelationClustering.AstraDevicePickLabels

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centerBook (cs : List (Fin n)) :=
  cs.map (fun c => wordBits (some c)) ++ [wordBits (n := n) none]

def centerFlags (cs : List (Fin n)) (p : Fin n → Bool × ℕ) :=
  cs.map (fun c => (p c).1) ++ [true]

theorem center_value (cs : List (Fin n)) (p : Fin n → Bool × ℕ) :
    pickValue (centerBook cs) (centerFlags cs p) = wordBits (meterFirst p cs).1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change pickValue (wordBits (some c)::centerBook cs) ((p c).1::centerFlags cs p) = _
    rw [pickValue,meterFirst]
    cases e : (p c).1 <;> simp [e,ih]

def centerRows (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j : ℤ) (u : ℕ) :=
  (List.finRange n).reverse.map fun i => centerFlags cs (probeAt get j u i)

theorem center_out (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j u : ℕ) :
    pickOut (centerBook cs) (centerRows get cs j u) =
      rawTable (sourceLabels (List.finRange n) get cs j u).1.val := by
  simp only [pickOut,centerRows,← List.map_reverse,List.reverse_reverse,List.map_map,
    Function.comp_def,center_value,sourceLabels,sourceTab,rawTable]

theorem center_steps (cs : List (Fin n)) :
    (pickBook (centerBook cs)).length = (cs.length+1)*(2*labelWidth n+2) := by
  induction cs with
  | nil => simp [centerBook,pickBook,protect_length,wordBits,field_length]
  | cons c cs ih =>
    change (pickBook (wordBits (some c)::centerBook cs)).length = _
    rw [pickBook,List.length_cons,List.length_append,protect_length,ih,List.length_cons]
    simp only [wordBits,field_length,List.length_nil]
    ring

abbrev PickData := List Tape × List Tape

def gridPick (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) : PickData :=
  let xs := List.finRange n
  let pts := enumerate xs S
  let T := pts.toFinset
  let a := meterScan (indexedScore xs get T T u k m) (ticks m)
  let j := a.1.1.1.getD 0
  let w := indexedWindow xs get T j u
  let cs := (Ratio.order xs w.1.1 w.1.2 pts.length pts T).1.1
  (centerBook cs,centerRows get cs j u)

theorem grid_pick (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let d := gridPick get S m u k
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    pickOut d.1 d.2 = rawTable grid.1.1.val := by
  intro d grid
  simp only [d,gridPick,grid,sourceGrid,sourcePartition]
  exact center_out _ _ _ _

theorem grid_book (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    let d := gridPick get S m u k
    (∀ bs ∈ d.2, bs.length = d.1.length) ∧ d.2.length = n ∧
      (pickBook d.1).length ≤ (n+n+1)*(2*(n+1)+2) := by
  intro d
  refine ⟨?_,by simp [d,gridPick,centerRows],?_⟩
  · intro bs hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    simp [centerFlags,d,gridPick,centerBook]
  · dsimp only [d,gridPick]
    rw [center_steps]
    have len : (enumerate (List.finRange n) S).length ≤ n :=
      by simpa using List.length_filter_le (fun i => decide (i ∈ S)) (List.finRange n)
    have width : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    apply Nat.mul_le_mul _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 width) 2)
    exact Nat.add_le_add_right ((order_length _ _ _ _ _ _).trans (Nat.add_le_add len len)) 1

#print axioms center_value
#print axioms center_out
#print axioms center_steps
#print axioms grid_pick
#print axioms grid_book
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
