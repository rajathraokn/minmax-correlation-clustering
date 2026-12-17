import CorrelationClustering.AstraSearchTrace
import CorrelationClustering.AstraMemoTrace

namespace CorrelationClustering.Astra.Exec.Bits.Radial

variable {V : Type*} [DecidableEq V]

def meterWindow (xs : List V) (d : V → V → ℚ) (U : Finset V) (j L : ℕ) :=
  let z := (neighbors j).1
  let outer := meterMemo xs (meterBall xs d U z.2 L) (fun _ => ∅)
  let bad := meterMemo xs (fun x =>
    let b := meterBall xs d U z.1 L x
    (outer.1 x \ b.1,b.2)) (fun _ => ∅)
  ((bad.1,outer.1),outer.2+bad.2)

theorem meterWindow_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (m k Z : ℕ) (U : Finset V) (j L : ℕ)
    (hj : j ≤ 4*m ∨ j ≤ 8*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let a := meterWindow xs d U j L
    let z := (neighbors j).1
    let outer := memo xs (ball d U z.2 L) (fun _ => ∅)
    a.1 = (memo xs (fun x => outer x \ ball d U z.1 L x) (fun _ => ∅),outer) ∧
    a.2 ≤ xs.length * (2*U.card) * (room xs d m k Z)^4 := by
  intro a z outer
  let C := U.card*(room xs d m k Z)^4
  have high := meterBall_spec all nd d m k Z U z.2 L (by
    simp only [z,(neighbors_spec j).1]; omega) hl
  have low := meterBall_spec all nd d m k Z U z.1 L (by
    simp only [z,(neighbors_spec j).1]; omega) hl
  let out := meterMemo xs (meterBall xs d U z.2 L) (fun _ => ∅)
  obtain ⟨eq,u⟩ := meterMemo_spec xs _ _ (fun _ => ∅) C high
  have eq' : out.1 = outer := eq
  obtain ⟨e,v⟩ := meterMemo_spec xs
    (fun x => (out.1 x \ (meterBall xs d U z.1 L x).1,(meterBall xs d U z.1 L x).2))
    (fun x => outer x \ ball d U z.1 L x) (fun _ => ∅) C
    (fun x => ⟨by simp only [eq',(low x).1],(low x).2⟩)
  refine ⟨Prod.ext e eq', (Nat.add_le_add u v).trans ?_⟩
  unfold C
  exact le_of_eq (by ring)

def meterLabels (xs : List V) (d : V → V → ℚ) (cs : List V) (j L : ℕ) :=
  meterMemo xs (fun x => meterFirst (fun y =>
    let z := test (d y x) j L
    (z.1.1,z.2)) cs) (fun _ => none)

theorem meterLabels_spec {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ)
    (m k Z : ℕ) (cs : List V) (j L : ℕ)
    (hj : j ≤ 4*m ∨ j ≤ 8*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let a := meterLabels xs d cs j L
    a.1 = memo xs (fun x => firstCenter (fun y => (test (d y x) j L).1.1) cs)
      (fun _ => none) ∧ a.2 ≤ xs.length * (cs.length * (room xs d m k Z)^4) := by
  apply meterMemo_spec
  intro x
  exact meterFirst_spec _ _ (fun y => room_test all d m k Z y x (by omega) hl) cs

def meterPartition (xs : List V) (d : V → V → ℚ) (points : List V) (T : Finset V)
    (r L p q : ℕ) :=
  let U := points.toFinset
  let a := meterSearch xs d U T L p q r
  let j := a.1.1.1.getD 0
  let w := meterWindow xs d U j L
  let b := Ratio.order xs w.1.1 w.1.2 points.length points T
  let cs := b.1
  let labels := meterLabels xs d cs.1 j L
  let good := T.filter (fun x => fails (w.1.1 x) (w.1.2 x) cs.1 = 0)
  let accesses := a.1.1.2 * (T.card * (2*U.card)) + xs.length * (2*U.card + cs.1.length)
  ((((labels.1,good),accesses + cs.2),a.1.2+b.2),a.2+w.2+labels.2)

theorem meterPartition_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (points : List V) (T : Finset V) (m k Z r L p q : ℕ)
    (hr : r ≤ m ∨ r ≤ 2*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let a := meterPartition xs d points T r L p q
    a.1 = partition xs d points T r L p q ∧
    a.2 ≤ a.1.1.2 * (room xs d m k Z)^4 := by
  let U := points.toFinset
  let a := meterSearch xs d U T L p q r
  let j := a.1.1.1.getD 0
  let w := meterWindow xs d U j L
  let cs := (Ratio.order xs w.1.1 w.1.2 points.length points T).1
  obtain ⟨eq,u⟩ := meterSearch_spec all nd d U T m k Z L p q r hr hl
  have hj : j ≤ 4*m ∨ j ≤ 8*k := by
    unfold j a
    rw [eq]
    have := search_le xs d U T L p q r
    omega
  obtain ⟨e,v⟩ := meterWindow_spec all nd d m k Z U j L hj hl
  obtain ⟨f,t⟩ := meterLabels_spec all d m k Z cs.1 j L hj hl
  constructor
  · unfold cs w j a U at f
    unfold j a U at e
    unfold U at eq
    simp only [meterPartition,f]
    simp only [e]
    simp only [eq,partition]
  · apply (Nat.add_le_add (Nat.add_le_add u v) t).trans
    change _ ≤ (a.1.1.2 * (T.card * (2*U.card)) +
      xs.length * (2*U.card + cs.1.length) + cs.2) * _
    rw [Nat.add_mul]
    apply le_trans _ (Nat.le_add_right _ _)
    change a.1.1.2 * (T.card * (2*U.card)) * _ +
      xs.length * (2*U.card) * _ + xs.length * (cs.1.length * _) ≤ _
    exact le_of_eq (by ring)

#print axioms meterWindow_spec
#print axioms meterLabels_spec
#print axioms meterPartition_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
