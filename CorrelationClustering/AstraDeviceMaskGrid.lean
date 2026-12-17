import CorrelationClustering.AstraDeviceDepthUnfold

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev MaskPair := List Bool × List Bool

def maskHits (xs : List Bool) := (xs.filter id).length

def maskFrac (a b d : ℕ) : UnitBox.ScoreRow :=
  if d = 0 then (a,0,1) else (a,b,d)

def maskJob (k m : ℕ) (rows : List MaskPair) :=
  ((rows.map (fun p => maskFrac 1 (maskHits p.1) (maskHits p.2))) ++
    rows.map (fun _ => maskFrac 0 k m)).reverse

def scoreMask (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (T : Finset (Fin n)) (j : ℤ) (u : ℕ) (x : Fin n) :=
  (enumerate xs T).map (fun y => (test (get y x).1 j u).1.1)

theorem mask_count (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (T : Finset (Fin n)) (j : ℤ) (u : ℕ) (x : Fin n) :
    maskHits (scoreMask xs get T j u x) = (indexedCount xs get T j u x).1 := by
  unfold maskHits scoreMask indexedCount
  generalize enumerate xs T = ys
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,Prod.fst_add,List.filter_cons]
    cases h : (test (get a x).1 j u).1.1 <;> simp [h,ih,Nat.add_comm]

theorem mask_frac (a b d : ℕ) : maskFrac a b d = scoreFields (a,b,d) := by
  simp only [maskFrac,scoreFields,Ratio.num,Ratio.den]
  split <;> rfl

def maskTests (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (T : Finset (Fin n)) (u j : ℕ) :=
  let z := (neighbors j).1
  (enumerate xs T).map (fun x => (scoreMask xs get T z.1 u x,scoreMask xs get T z.2 u x))

theorem mask_job (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (T : Finset (Fin n)) (u k m j : ℕ) :
    maskJob k m (maskTests xs get T u j) = (scoreTerms xs get T u k m j).reverse.map scoreFields := by
  simp only [maskJob,maskTests,scoreTerms,List.map_reverse,List.map_append,List.map_map,
    Function.comp_def,mask_count,mask_frac]

def maskGrid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u : ℕ) :=
  let xs := List.finRange n
  (ticks m).map (maskTests xs get (enumerate xs S).toFinset u)

theorem mask_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    (maskGrid get S m u).map (maskJob k m) = scoreJobs get S m u k := by
  simp only [maskGrid,scoreJobs,List.map_map,Function.comp_def,mask_job]

def maskOutput (s : ℕ × ℕ × List (List MaskPair)) :=
  packedScores ((s.2.2.map (maskJob s.1 s.2.1)).map UnitBox.scoreFold)

theorem mask_output (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) (z : Tape) :
    maskOutput (k,m,maskGrid get S m u) ++ false::z =
      unfoldFeed ((scoreJobs get S m u k).map UnitBox.scoreFold) z := by
  simp only [maskOutput,mask_grid,unfold_wire]

theorem mask_shape (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u : ℕ) :
    let rows := maskGrid get S m u
    rows.length = m ∧ ∀ r ∈ rows, r.length ≤ n ∧ ∀ p ∈ r, p.1.length ≤ n ∧ p.2.length ≤ n := by
  intro rows
  constructor
  · simp [rows,maskGrid,ticks]
  · intro r hr
    unfold rows maskGrid at hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    have le (T : Finset (Fin n)) : (enumerate (List.finRange n) T).length ≤ n :=
      (List.length_filter_le _ _).trans_eq List.length_finRange
    constructor
    · rw [maskTests,List.length_map]
      exact le _
    · intro p hp
      unfold maskTests at hp
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
      simp only [scoreMask,List.length_map]
      exact ⟨le _,le _⟩

#print axioms mask_count
#print axioms mask_frac
#print axioms mask_job
#print axioms mask_grid
#print axioms mask_output
#print axioms mask_shape
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
