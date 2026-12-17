import CorrelationClustering.AstraMatrixRead
import CorrelationClustering.AstraSearchTrace

namespace CorrelationClustering.Astra.Exec.Bits.Radial

theorem test_cubic {x : ℚ} {j : ℤ} {d H : ℕ} (big : 16 ≤ H)
    (a : digits x ≤ H) (b : j.natAbs ≤ H) (c : d ≤ H) : (test x j d).2 ≤ H^3 := by
  have size {m : ℕ} (h : m ≤ H) : m.size ≤ H := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h
  have aux (i : ℤ) (l : ℕ) (u : i.natAbs ≤ H) (v : l ≤ H) (p : 0 < l) :
      (cross x i l).2 ≤ cmpFee H := by
    have le : span x i l ≤ H := max_le a (max_le (size u) (size v))
    apply (cross_spec x i l p).2.trans
    unfold cmpFee mulFee
    gcongr
  have high : cmpFee H + 2*d.size + 1 ≤ H^3 := by
    have := size c
    have h := Nat.mul_le_mul_right (H^2) big
    unfold cmpFee mulFee
    nlinarith
  simp only [test,emptyFuel_spec (Nat.size_le.mp (le_refl d.size)),decide_eq_true_eq]
  apply le_trans _ high
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  split
  · exact aux 0 1 (by simp) (by omega) (by decide)
  · exact aux j d b c (by omega)

variable {n : ℕ}

theorem probe_budget {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (d : Fin n → Fin n → ℚ) (m k Z : ℕ) (x y : Fin n) {j : ℤ} {L c : ℕ}
    (hj : j.natAbs ≤ 4*m+1 ∨ j.natAbs ≤ 8*k+1 ∨ j.natAbs ≤ 2)
    (hl : L ≤ 32768*Z ∨ L = lightZ k Z) (hc : c ≤ xs.length^2 * (2*vertexFee n)) :
    (test (d x y) j L).2 + c ≤ (room xs d m k Z)^4 := by
  let H := room xs d m k Z
  obtain ⟨a,u,v,w,t,_⟩ := room_bounds xs d m k Z
  have b : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have s : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have f : 2*vertexFee n ≤ H := by unfold vertexFee; omega
  have key : c ≤ H^3 := hc.trans (calc
    _ ≤ H^2*H := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) f
    _ = H^3 := by ring)
  have size : widest d (xs.product xs) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have z := (widest_le _ _ _).mp size (x,y) (by simp [all])
  apply (Nat.add_le_add (test_cubic (by omega) z (by omega) (by omega)) key).trans
  rw [pow_succ H 3,← mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

def indexedCount (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (U : Finset (Fin n)) (j : ℤ) (L : ℕ) (x : Fin n) :=
  ((enumerate xs U).map (fun y =>
    let a := get y x
    let z := test a.1 j L
    ((if z.1.1 then 1 else 0 : ℕ),z.2+a.2))).sum

theorem indexedCount_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (m k Z : ℕ) (U : Finset (Fin n)) (j : ℤ) (L : ℕ) (x : Fin n)
    (hj : j.natAbs ≤ 4*m+1 ∨ j.natAbs ≤ 8*k+1 ∨ j.natAbs ≤ 2)
    (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let a := indexedCount xs (meterMatrix xs read).1 U j L x
    let d := (readMatrix xs read).1
    a.1 = (ball d U j L x).card ∧
    a.2 ≤ U.card * (room xs d m k Z)^4 := by
  obtain ⟨eq,h⟩ := meterMatrix_spec xs read
  have clean : (enumerate xs U).Nodup := nd.filter _
  let get := (meterMatrix xs read).1
  let d := fun i j => (get i j).1
  rw [← eq]
  dsimp only [indexedCount]
  rw [← List.sum_toFinset _ clean,enum_eq all]
  constructor
  · simp [Prod.fst_sum,ball]
  · rw [Prod.snd_sum]
    apply le_trans (Finset.sum_le_sum (g := fun _ => (room xs d m k Z)^4)
      (fun y _ => probe_budget all d m k Z y x hj hl (h y x)))
    simp [d,get]

def indexedScore (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (U T : Finset (Fin n)) (L p q j : ℕ) :=
  let tests := enumerate xs T
  let z := neighbors j
  let rows := tests.map fun x =>
    let a := indexedCount xs get U z.1.1 L x
    let b := indexedCount xs get U z.1.2 L x
    (((1,a.1,b.1) : Ratio.Term),a.2+b.2)
  (Ratio.check (rows.map Prod.fst ++ tests.map (fun _ => (0,p,q))), (rows.map Prod.snd).sum)

theorem indexedScore_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (m k Z : ℕ) (U T : Finset (Fin n)) (L p q j : ℕ)
    (hj : j ≤ 4*m ∨ j ≤ 8*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let a := indexedScore xs (meterMatrix xs read).1 U T L p q j
    let d := (readMatrix xs read).1
    a.1 = score xs d U T L p q j ∧
    a.2 ≤ T.card * (2*U.card) * (room xs d m k Z)^4 := by
  have lo (x) := indexedCount_spec all nd read m k Z U (neighbors j).1.1 L x
    (by rw [(neighbors_spec j).1]; dsimp only; omega) hl
  have hi (x) := indexedCount_spec all nd read m k Z U (neighbors j).1.2 L x
    (by rw [(neighbors_spec j).1]; dsimp only; omega) hl
  have clean : (enumerate xs T).Nodup := nd.filter _
  constructor
  · have l (x) := (lo x).1
    have r (x) := (hi x).1
    simp only [indexedScore,List.map_map,Function.comp_def,l,r,score]
  · let C := U.card * (room xs (readMatrix xs read).1 m k Z)^4
    simp only [indexedScore,List.map_map,Function.comp_def,← List.sum_toFinset _ clean,enum_eq all]
    apply le_trans (Finset.sum_le_sum (g := fun _ => C+C)
      (fun x _ => Nat.add_le_add (lo x).2 (hi x).2))
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,C]
    exact le_of_eq (by ring)

def indexedSearch (xs : List (Fin n)) (read : Query (Fin n))
    (U T : Finset (Fin n)) (L p q r : ℕ) :=
  let tab := meterMatrix xs read
  let a := meterScan (indexedScore xs tab.1 U T L p q) (ticks r)
  (a.1,tab.2,a.2)

theorem indexedSearch_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (m k Z : ℕ) (U T : Finset (Fin n)) (L p q r : ℕ)
    (hr : r ≤ m ∨ r ≤ 2*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let a := indexedSearch xs read U T L p q r
    let d := (readMatrix xs read).1
    a.1 = search xs d U T L p q r ∧ a.2.1 = (readMatrix xs read).2 ∧
    a.2.2 ≤ a.1.1.2 * (T.card * (2*U.card)) * (room xs d m k Z)^4 := by
  dsimp only [indexedSearch,search]
  rw [Nat.mul_assoc]
  suffices h : ∀ j ∈ ticks r, j ≤ 4*m ∨ j ≤ 8*k by
    obtain ⟨eq,u⟩ := meterScan_spec _ _ _ (ticks r)
      (fun j hj => indexedScore_spec all nd read m k Z U T L p q j (h j hj) hl)
    exact ⟨eq,rfl,u⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have := List.mem_range.mp hi
  rw [midpoint_spec]
  dsimp only
  omega

#print axioms test_cubic
#print axioms probe_budget
#print axioms indexedCount_spec
#print axioms indexedScore_spec
#print axioms indexedSearch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
