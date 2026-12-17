import CorrelationClustering.AstraTickScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

def partition (xs : List V) (d : V → V → ℚ) (points : List V) (T : Finset V)
    (m : ℕ) (L p q : ℕ) : (Pass V × ℕ) × ℕ :=
  let U := points.toFinset
  let a := search xs d U T L p q m
  let j := a.1.1.getD 0
  let bounds := (neighbors j).1
  let outer := memo xs (ball d U bounds.2 L) (fun _ => ∅)
  let bad := memo xs (fun x => outer x \ ball d U bounds.1 L x) (fun _ => ∅)
  let b := Ratio.order xs bad outer points.length points T
  let cs := b.1
  let labels := memo xs (fun x => firstCenter (fun y => (test (d y x) j L).1.1) cs.1) (fun _ => none)
  let good := T.filter (fun x => fails (bad x) (outer x) cs.1 = 0)
  let accesses := a.1.2 * (T.card * (2*U.card)) + xs.length * (2*U.card + cs.1.length)
  (((labels,good),accesses + cs.2),a.2+b.2)

theorem partition_eq (xs : List V) (d : V → V → ℚ) (points : List V) (T : Finset V)
    (m L p q : ℕ) :
    partition xs d points T m L p q =
      Ratio.partition xs d points T m (8*m*(1/(L : ℚ))) (1/L) p q := by
  simp only [partition,Ratio.partition,search_eq,fallback,high_eq,low_eq,test_eq,Int.cast_natCast]
  rfl

def light (d : V → V → ℚ) (U : Finset V) (L M : ℕ) :=
  U.filter (fun v => (U.filter (fun w => (test (d v w) 1 L).1.1)).card ≤ M)

omit [DecidableEq V] in
theorem light_eq (d : V → V → ℚ) (U : Finset V) (L M : ℕ) :
    light d U L M = lightTests d U (1/L) M := by
  ext x
  simp [light,lightTests,test_eq]

def cover (xs : List V) (d : V → V → ℚ) (U : Finset V) (L k : ℕ) :
    ℕ → Finset V → (List (Pass V) × ℕ) × ℕ
  | 0, _ => (([],0),0)
  | j+1, T =>
    let p := partition xs d (enumerate xs U) T (2*k) L 1 2
    let a := cover xs d U L k j (T \ p.1.1.2)
    ((p.1.1 :: a.1.1,p.1.2+a.1.2),p.2+a.2)

theorem cover_eq (xs : List V) (d : V → V → ℚ) (U : Finset V) (L k j : ℕ) (T : Finset V) :
    cover xs d U L k j T =
      Ratio.cover xs d U (8*(2*k : ℕ)*(1/(L : ℚ))) (1/L) k j T := by
  induction j generalizing T <;> simp only [cover,Ratio.cover,partition_eq, *]

#print axioms partition_eq
#print axioms cover_eq
end CorrelationClustering.Astra.Exec.Bits.Radial
