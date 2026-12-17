import CorrelationClustering.AstraThresholdPair
import CorrelationClustering.AstraMidBits

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*}

def ball (d : V → V → ℚ) (U : Finset V) (j : ℤ) (L : ℕ) (x : V) :=
  U.filter (fun y => (test (d y x) j L).1.1)

theorem ball_eq (d : V → V → ℚ) (U : Finset V) (j : ℤ) (L : ℕ) :
    ball d U j L = Grid.ball d U ((j : ℚ)/L) := by
  funext x
  ext y
  simp [ball,Grid.ball,test_eq]

theorem low_eq (d : V → V → ℚ) (U : Finset V) (j L : ℕ) :
    ball d U (neighbors j).1.1 L = Grid.ball d U (atTick j L - 1/L) := by
  rw [(neighbors_spec j).1,ball_eq]
  simp [atTick,sub_div]

theorem high_eq (d : V → V → ℚ) (U : Finset V) (j L : ℕ) :
    ball d U (neighbors j).1.2 L = Grid.ball d U (atTick j L + 1/L) := by
  rw [(neighbors_spec j).1,ball_eq]
  simp [atTick,add_div]

variable [DecidableEq V]

def score (xs : List V) (d : V → V → ℚ) (U T : Finset V) (L p q j : ℕ) :=
  let tests := enumerate xs T
  let z := neighbors j
  let f := fun x => (1,(ball d U z.1.1 L x).card,(ball d U z.1.2 L x).card)
  Ratio.check (tests.map f ++ tests.map (fun _ => (0,p,q)))

theorem score_eq (xs : List V) (d : V → V → ℚ) (U T : Finset V) (L p q j : ℕ) :
    score xs d U T L p q j = Ratio.score xs d U T (atTick j L) (1/L) p q := by
  simp only [score,Ratio.score,Ratio.ringTerm,low_eq,high_eq]
  rfl

theorem hit_eq (xs : List V) (d : V → V → ℚ) (U T : Finset V) (L p q m i : ℕ)
    (hi : i < m) :
    score xs d U T L p q (midpoint m i).1 =
      Ratio.passes xs d U T (8*m*(1/(L : ℚ))) (1/L) p q (atTick (midpoint m i).1 L) := by
  rw [score_eq,Ratio.passes]
  simp only [decide_eq_true (midpoint_range m i L hi),Bool.true_and]

#print axioms low_eq
#print axioms hit_eq
end CorrelationClustering.Astra.Exec.Bits.Radial
