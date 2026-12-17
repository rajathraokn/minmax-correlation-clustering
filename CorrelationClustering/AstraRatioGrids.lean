import CorrelationClustering.AstraRatioPartition

namespace CorrelationClustering.Astra.Exec.Bits.Ratio
variable {V : Type*} [DecidableEq V] {xs : List V}

def cover (xs : List V) (d : V → V → ℚ) (U : Finset V) (R t : ℚ) (k : ℕ) :
    ℕ → Finset V → (List (Pass V) × ℕ) × ℕ
  | 0, _ => (([],0),0)
  | j+1, T =>
    let p := partition xs d (enumerate xs U) T (2*k) R t 1 2
    let a := cover xs d U R t k j (T \ p.1.1.2)
    ((p.1.1 :: a.1.1,p.1.2+a.1.2),p.2+a.2)

theorem cover_spec (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (U : Finset V) (R t : ℚ) (k j : ℕ) (T : Finset V)
    {H : ℕ} (big : 16 ≤ H) (size : 2*xs.length ≤ H) :
    let a := cover xs d U R t k j T
    a.1 = passTables xs d U R t k j T ∧ a.2 ≤ j*cap xs.length (2*k) H := by
  induction j generalizing T with
  | zero => simp [cover,passTables]
  | succ j ih =>
    obtain ⟨eq,le⟩ := partition_spec all nd d (enumerate xs U) (List.length_filter_le _ _)
      T (2*k) R t 1 2 big size (by omega) (by omega)
    norm_num only [Nat.cast_one,Nat.cast_ofNat] at eq
    simp only [cover,passTables,eq,(ih _).1,Nat.succ_mul j,add_comm (j*_)]
    exact ⟨trivial,Nat.add_le_add le (ih _).2⟩

def compute (xs : List V) (d : V → V → ℚ) (S : Finset V) (D μ R t : ℚ) (k M : ℕ) :=
  let pts := enumerate xs S
  let m := ⌊D / (32*μ)⌋₊
  let p := partition xs d pts pts.toFinset m (8*m*μ) μ k m
  let U := pts.toFinset \ p.1.1.2
  let a := cover xs d U R t k k (lightTests d U R M)
  ((((p.1.1.1,U),a.1.1),p.1.2+a.1.2),p.2+a.2)

theorem compute_spec (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (S : Finset V) (D μ R t : ℚ) (k M : ℕ)
    {H : ℕ} (big : 16 ≤ H) (size : 2*xs.length ≤ H) (hk : k ≤ H)
    (hm : ⌊D / (32*μ)⌋₊ ≤ H) :
    let a := compute xs d S D μ R t k M
    a.1 = grids xs d S D μ R t k M ∧
    a.2 ≤ cap xs.length ⌊D / (32*μ)⌋₊ H + k*cap xs.length (2*k) H := by
  let pts := enumerate xs S
  let m := ⌊D / (32*μ)⌋₊
  obtain ⟨eq,le⟩ := partition_spec all nd d pts (List.length_filter_le _ _) pts.toFinset m
    (8*m*μ) μ k m big size hk hm
  have c (U T : Finset V) := cover_spec all nd d U R t k k T big size
  unfold pts m at eq
  simp only [compute,grids,eq,(c _ _).1]
  exact ⟨trivial,Nat.add_le_add le (c _ _).2⟩

#print axioms cover_spec
#print axioms compute_spec
end CorrelationClustering.Astra.Exec.Bits.Ratio
