import CorrelationClustering.AstraRadialRoom

namespace CorrelationClustering.Astra.Exec.Bits.Radial

theorem ball_sum {V : Type*} (U : Finset V) (charge : V → ℕ) (H : ℕ)
    (bound : ∀ y ∈ U, charge y ≤ H^4) :
    (∑ y ∈ U, charge y) ≤ U.card * H^4 := by
  simpa using (Finset.sum_le_sum (g := fun _ => H^4) bound)

theorem double_count (a b X : ℕ) (ha : a ≤ X) (hb : b ≤ X) : a+b ≤ 2*X := by omega

theorem ball_bill {V : Type*} {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ)
    (m k Z : ℕ) (x : V) (U : Finset V) (j : ℤ) (L : ℕ)
    (hj : j.natAbs ≤ 4*m+1 ∨ j.natAbs ≤ 8*k+1 ∨ j.natAbs ≤ 2)
    (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    (∑ y ∈ U, (test (d y x) j L).2) ≤ U.card * (room xs d m k Z)^4 := by
  apply ball_sum
  intro y _
  exact room_test all d m k Z y x hj hl

theorem pair_bill {V : Type*} {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ)
    (m k Z : ℕ) (x : V) (U : Finset V) (j L : ℕ)
    (hj : j ≤ 4*m ∨ j ≤ 8*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    (∑ y ∈ U, (test (d y x) (neighbors j).1.1 L).2) +
    (∑ y ∈ U, (test (d y x) (neighbors j).1.2 L).2) ≤ 2*(U.card * (room xs d m k Z)^4) := by
  rw [(neighbors_spec j).1]
  apply double_count <;> apply ball_bill all d m k Z x U _ L _ hl <;> omega

theorem score_list_bill {V : Type*} {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ)
    (m k Z : ℕ) (centers : List V) (U : Finset V) (j L : ℕ)
    (hj : j ≤ 4*m ∨ j ≤ 8*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    (centers.map (fun x =>
      (∑ y ∈ U, (test (d y x) (neighbors j).1.1 L).2) +
      (∑ y ∈ U, (test (d y x) (neighbors j).1.2 L).2))).sum ≤
      centers.length * (2*(U.card * (room xs d m k Z)^4)) := by
  induction centers with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (rest.length * _)]
    exact Nat.add_le_add (pair_bill all d m k Z x U j L hj hl) ih

variable {V : Type*} [DecidableEq V]

def meterCount (xs : List V) (d : V → V → ℚ) (U : Finset V) (j : ℤ) (L : ℕ) (x : V) :=
  ((enumerate xs U).map (fun y =>
    let z := test (d y x) j L
    ((if z.1.1 then 1 else 0 : ℕ),z.2))).sum

theorem meterCount_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (U : Finset V) (j : ℤ) (L : ℕ) (x : V) :
    meterCount xs d U j L x = ((ball d U j L x).card, ∑ y ∈ U, (test (d y x) j L).2) := by
  have clean : (enumerate xs U).Nodup := nd.filter _
  rw [meterCount,← List.sum_toFinset _ clean,enum_eq all]
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,ball]

def meterScore (xs : List V) (d : V → V → ℚ) (U T : Finset V) (L p q j : ℕ) :=
  let tests := enumerate xs T
  let z := neighbors j
  let rows := tests.map fun x =>
    let a := meterCount xs d U z.1.1 L x
    let b := meterCount xs d U z.1.2 L x
    (((1,a.1,b.1) : Ratio.Term),a.2+b.2)
  (Ratio.check (rows.map Prod.fst ++ tests.map (fun _ => (0,p,q))), (rows.map Prod.snd).sum)

theorem meterScore_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (U T : Finset V) (m k Z L p q j : ℕ)
    (hj : j ≤ 4*m ∨ j ≤ 8*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let a := meterScore xs d U T L p q j
    a.1 = score xs d U T L p q j ∧
    a.2 ≤ T.card * (2*U.card) * (room xs d m k Z)^4 := by
  have len : (enumerate xs T).length = T.card := by
    rw [← List.toFinset_card_of_nodup (show (enumerate xs T).Nodup from nd.filter _),enum_eq all]
  have h := score_list_bill all d m k Z (enumerate xs T) U j L hj hl
  rw [len] at h
  simp only [meterScore, List.map_map, Function.comp_def, meterCount_spec all nd, score, mul_assoc]
  exact ⟨trivial,h⟩

#print axioms ball_sum
#print axioms double_count
#print axioms ball_bill
#print axioms pair_bill
#print axioms score_list_bill
#print axioms meterCount_spec
#print axioms meterScore_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
