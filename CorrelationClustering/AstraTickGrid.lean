import CorrelationClustering.AstraTickPartition

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

def compute (xs : List V) (d : V → V → ℚ) (S : Finset V) (m u L k M : ℕ) :=
  let pts := enumerate xs S
  let p := partition xs d pts pts.toFinset m u k m
  let U := pts.toFinset \ p.1.1.2
  let a := cover xs d U L k k (light d U (256*u) M)
  ((((p.1.1.1,U),a.1.1),p.1.2+a.1.2),p.2+a.2)

theorem light_scale (k Z : ℕ) (hk : 0 < k) :
    8*((2*k : ℕ) : ℚ)*(1/(lightZ k Z : ℚ)) = 1/((128*Z : ℕ) : ℚ)/256 := by
  by_cases z : Z = 0
  · simp [lightZ,z]
  unfold lightZ
  push_cast
  field_simp
  ring

theorem shrink (u : ℕ) : 1/((256*u : ℕ) : ℚ) = 1/(u : ℚ)/256 := by
  push_cast
  ring

theorem compute_eq (xs : List V) (d : V → V → ℚ) (S : Finset V) (K Z k M : ℕ)
    (hk : 0 < k) :
    let μ := 1/((128*Z : ℕ) : ℚ)
    compute xs d S (count K Z).1 (128*Z) (lightZ k Z) k M =
      Ratio.compute xs d S (1/K) μ (μ/256) (1/(lightZ k Z)) k M := by
  have m : (count K Z).1 = ⌊(1 / (K : ℚ)) / (32 * (1 / ((128 * Z : ℕ) : ℚ)))⌋₊ := by
    rw [(count_spec K Z).1]
    push_cast
    exact (count_value K Z).symm
  simp only [compute,Ratio.compute,partition_eq,cover_eq,light_eq,shrink,light_scale k Z hk,m]

def near (d : V → V → ℚ) (u : ℕ) (a b : V) := (test (d a b) 2 (256*u)).1.1

omit [DecidableEq V] in
theorem near_eq (d : V → V → ℚ) (u : ℕ) :
    near d u = fun a b => decide (d a b ≤ 2*(1/(u : ℚ)/256)) := by
  funext a b
  simp only [near,test_eq]
  apply decide_eq_decide.mpr
  push_cast
  ring_nf

def join (xs : List V) (d : V → V → ℚ) (S U : Finset V) (u : ℕ)
    (p : V → Option V) (f : V → V) :=
  let hit := (U.filter (fun a => ∃ b ∈ S, b ∉ U ∧ (test (d b a) 1 (4*u)).1.2)).image f
  let out := labelTable xs (attach U p f (· ∈ hit))
  (out.1,out.2 + U.card*S.card)

theorem join_eq (xs : List V) (d : V → V → ℚ) (S U : Finset V) (u : ℕ)
    (p : V → Option V) (f : V → V) :
    join xs d S U u p f = joinTable xs d S U (1/u) p f := by
  have eq : 1/((4*u : ℕ) : ℚ) = 1/(u : ℚ)/4 := by push_cast; ring
  have hit : U.filter (fun a => ∃ b ∈ S, b ∉ U ∧ (test (d b a) 1 (4*u)).1.2) =
      U.filter (fun a => ∃ b ∈ S, b ∉ U ∧ d b a < 1 / (u : ℚ) / 4) := by
    ext a
    simp only [Finset.mem_filter,test_eq,Int.cast_one,eq,decide_eq_true_eq]
  exact congrArg (fun A : Finset V =>
    let out := labelTable xs (attach U p f (· ∈ A.image f))
    (out.1,out.2+U.card*S.card)) hit

#print axioms compute_eq
#print axioms near_eq
#print axioms join_eq
end CorrelationClustering.Astra.Exec.Bits.Radial
