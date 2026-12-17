import CorrelationClustering.AstraDeviceDepthSuffix

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev RingRow := Bool × List (Bool × Bool)

def ringHit : List (Bool × Bool) → Bool
  | [] => false
  | (u,v)::xs => if u then v else ringHit xs

def ringFlag (x : RingRow) := x.1 && ringHit x.2

def ringTests (bad outer : Finset (Fin n)) (cs : List (Fin n)) :=
  cs.map fun c => (maskBit outer c,maskBit bad c)

theorem ring_hit (bad outer : Finset (Fin n)) (cs : List (Fin n)) :
    ringHit (ringTests bad outer cs) = true ↔ fails bad outer cs ≠ 0 := by
  induction cs with
  | nil => simp [ringTests,ringHit,fails]
  | cons c cs ih =>
    rw [show ringTests bad outer (c::cs) =
      (maskBit outer c,maskBit bad c)::ringTests bad outer cs from rfl,ringHit,fails]
    by_cases h : c ∈ outer
    · simp [maskBit_iff,h]
    · simp [maskBit_iff,h,ih]

def ringRows (S : Finset (Fin n)) (bad outer : Fin n → Finset (Fin n)) (cs : List (Fin n)) :=
  (List.finRange n).map fun i => (maskBit S i,ringTests (bad i) (outer i) cs)

theorem ring_masks (S : Finset (Fin n)) (bad outer : Fin n → Finset (Fin n)) (cs : List (Fin n)) :
    let rows := ringRows S bad outer cs
    rows.map Prod.fst = packedMask S ∧
    rows.map ringFlag = packedMask (S \ S.filter fun i => fails (bad i) (outer i) cs = 0) := by
  intro rows
  constructor
  · simp [rows,ringRows,packedMask,Function.comp_def]
  simp only [rows,ringRows,packedMask,List.map_map]
  apply List.map_eq_map_iff.mpr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp_def,ringFlag,maskBit_iff,ring_hit]
  tauto

def gridTests (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :=
  let xs := List.finRange n
  let pts := enumerate xs S
  let T := pts.toFinset
  let a := meterScan (indexedScore xs get T T u k m) (ticks m)
  let j := a.1.1.1.getD 0
  let w := indexedWindow xs get T j u
  let cs := (Ratio.order xs w.1.1 w.1.2 pts.length pts T).1.1
  ringRows S w.1.1 w.1.2 cs

theorem grid_masks (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let rows := gridTests get S m u k
    let U := (sourceGrid (List.finRange n) get S m u L k M).1.1.1.1.2
    rows.map Prod.fst = packedMask S ∧ rows.map ringFlag = packedMask U := by
  intro rows U
  have eq := enum_eq (fun i : Fin n => List.mem_finRange i) S
  simp only [rows,gridTests,U,sourceGrid,sourcePartition,eq]
  exact ring_masks _ _ _ _

theorem grid_size (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    let rows := gridTests get S m u k
    rows.length = n ∧ ∀ x ∈ rows, x.2.length ≤ n+n := by
  intro rows
  refine ⟨by simp [rows,gridTests,ringRows],?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  simp only [ringTests,List.length_map]
  apply (order_length _ _ _ _ _ _).trans
  have h : (enumerate (List.finRange n) S).length ≤ n :=
    by simpa using List.length_filter_le (fun i => decide (i ∈ S)) (List.finRange n)
  exact Nat.add_le_add h h

#print axioms ring_hit
#print axioms ring_masks
#print axioms grid_masks
#print axioms grid_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
