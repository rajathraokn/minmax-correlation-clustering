import CorrelationClustering.AstraMemoTrace
import CorrelationClustering.AstraIndexedSearch
namespace CorrelationClustering.Astra.Exec.Bits.Radial

theorem probe_total {V : Type*} [DecidableEq V] {xs : List V} (all : ∀ i, i ∈ xs)
    (nd : xs.Nodup) (U : Finset V) (p : V → Bool × ℕ) (H : ℕ)
    (h : ∀ y, (p y).2 ≤ H^4) :
    ((enumerate xs U).map (fun y => (p y).2)).sum ≤ U.card * H^4 := by
  have clean : (enumerate xs U).Nodup := nd.filter _
  rw [← List.sum_toFinset _ clean,enum_eq all]
  exact ball_sum _ _ _ (fun y _ => h y)

theorem probe_first {V : Type*} (p : V → Bool × ℕ) (hit : V → Bool)
    (cs : List V) (C : ℕ) (h : ∀ y, (p y).1 = hit y ∧ (p y).2 ≤ C) :
    (meterFirst p cs).1 = firstCenter hit cs ∧ (meterFirst p cs).2 ≤ cs.length*C := by
  have eq : (fun y => (p y).1) = hit := funext (fun y => (h y).1)
  simpa only [eq] using meterFirst_spec p C (fun y => (h y).2) cs

variable {n : ℕ}

def probeAt (get : Fin n → Fin n → ℚ × ℕ) (j : ℤ) (L : ℕ) (x y : Fin n) :=
  let a := get y x
  let z := test a.1 j L
  (z.1.1,z.2+a.2)

theorem probeAt_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (read : Query (Fin n)) (m k Z : ℕ) (j : ℤ) (L : ℕ)
    (hj : j.natAbs ≤ 4*m+1 ∨ j.natAbs ≤ 8*k+1 ∨ j.natAbs ≤ 2)
    (hl : L ≤ 32768*Z ∨ L = lightZ k Z) (x y : Fin n) :
    let a := probeAt (meterMatrix xs read).1 j L x y
    let d := (readMatrix xs read).1
    a.1 = (test (d y x) j L).1.1 ∧ a.2 ≤ (room xs d m k Z)^4 := by
  obtain ⟨eq,h⟩ := meterMatrix_spec xs read
  rw [← eq]
  exact ⟨rfl,probe_budget all (fun i j => ((meterMatrix xs read).1 i j).1) m k Z y x hj hl (h y x)⟩

def indexedBall (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (U : Finset (Fin n)) (j : ℤ) (L : ℕ) (x : Fin n) :=
  let rows := (enumerate xs U).map (fun y => (y,probeAt get j L x y))
  (((rows.filter (fun r => r.2.1)).map Prod.fst).toFinset,
    (rows.map (fun r => r.2.2)).sum)

theorem indexedBall_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (m k Z : ℕ) (U : Finset (Fin n)) (j : ℤ) (L : ℕ)
    (hj : j.natAbs ≤ 4*m+1 ∨ j.natAbs ≤ 8*k+1 ∨ j.natAbs ≤ 2)
    (hl : L ≤ 32768*Z ∨ L = lightZ k Z) (x : Fin n) :
    let a := indexedBall xs (meterMatrix xs read).1 U j L x
    let d := (readMatrix xs read).1
    a.1 = ball d U j L x ∧ a.2 ≤ U.card*(room xs d m k Z)^4 := by
  have h := probeAt_spec all read m k Z j L hj hl x
  constructor
  · ext y
    simp [indexedBall,ball,enumerate,all,List.mem_map,← (h y).1]
    generalize probeAt (meterMatrix xs read).1 j L x y = z
    rcases z with ⟨b,c⟩
    cases b <;> simp
  · simp only [indexedBall,List.map_map,Function.comp_def]
    exact probe_total all nd U (probeAt (meterMatrix xs read).1 j L x) _ (fun y => (h y).2)

def indexedLabels (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (cs : List (Fin n)) (j L : ℕ) :=
  meterMemo xs (fun x => meterFirst (probeAt get j L x) cs) (fun _ => none)

theorem indexedLabels_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (read : Query (Fin n)) (m k Z : ℕ) (cs : List (Fin n)) (j L : ℕ)
    (hj : j ≤ 4*m ∨ j ≤ 8*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let a := indexedLabels xs (meterMatrix xs read).1 cs j L
    let d := (readMatrix xs read).1
    a.1 = memo xs (fun x => firstCenter (fun y => (test (d y x) j L).1.1) cs)
      (fun _ => none) ∧ a.2 ≤ xs.length * (cs.length * (room xs d m k Z)^4) := by
  apply meterMemo_spec
  intro x
  exact probe_first _ _ cs _ (probeAt_spec all read m k Z j L (by omega) hl x)
#print axioms probe_total
#print axioms probe_first
#print axioms probeAt_spec
#print axioms indexedBall_spec
#print axioms indexedLabels_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
