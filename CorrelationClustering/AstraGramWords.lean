import CorrelationClustering.AstraDotBits

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face Matrix
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] [DecidableEq ι] [Fintype ι]
  {xs : List κ} {is : List ι}

def gramBits (m M : ℕ) := m*(M+M+1)
def gramFee (m l M : ℕ) :=
  (l^2+l) * (m * (scalarFee (gramBits m M) + scalarFee (gramBits m M)))

def gramDot (ids : List ι) (M : ℕ) (u v : ι → ℤ) :=
  accumulate (gramBits (Fintype.card ι) M) (fun j => word (u j)) (fun j => word (v j)) ids.dedup

theorem gramDot_spec (all : ∀ l, l ∈ is) (M : ℕ) (u v : ι → ℤ)
    (hu : ∀ l, |u l| ≤ M) (hv : ∀ l, |v l| ≤ M) :
    let z := gramDot is M u v
    let m := Fintype.card ι
    (z.1.1 : ℚ) = ((u ⬝ᵥ v : ℤ) : ℚ) ∧
    z.2 ≤ m*(scalarFee (gramBits m M)+scalarFee (gramBits m M)) := by
  obtain ⟨eq,_,le⟩ := dot_spec all _ _ (fun j => Width.int (hu j)) (fun j => Width.int (hv j))
    (le_refl (gramBits (Fintype.card ι) M))
  have cast : (fun j => (u j : ℚ)) ⬝ᵥ (fun j => (v j : ℚ)) = ((u ⬝ᵥ v : ℤ) : ℚ) := by
    simp [dotProduct]
  rw [cast] at eq
  refine ⟨?_,le⟩
  simp only [gramDot,eq]
  rfl

/-- Materialize both integer products once before the determinant calls. -/
def gram (ks : List κ) (ids : List ι) (M : ℕ) (T : Matrix ι κ ℤ) (c : ι → ℤ) :=
  let column := fun j l => T l j
  let G := Matrix.of fun i j => ((gramDot ids M (column i) (column j)).1.1 : ℚ)
  let d := fun j => ((gramDot ids M (column j) c).1.1 : ℚ)
  ((Elim.table ks G).1,(Elim.store ks 0 d).1)

omit [Fintype κ] in
theorem gram_eq (all : ∀ j, j ∈ xs) (cover : ∀ l, l ∈ is)
    (M : ℕ) (T : Matrix ι κ ℤ) (c : ι → ℤ)
    (small : ∀ l j, |T l j| ≤ M) (bound : ∀ l, |c l| ≤ M) :
    gram xs is M T c =
      ((Tᵀ*T).map (Int.castRingHom ℚ),fun j => ((Tᵀ *ᵥ c) j : ℚ)) := by
  simp only [gram,Elim.table_eq all,Elim.store_eq all]
  exact Prod.ext (Matrix.ext fun i j =>
    (gramDot_spec cover M (fun l => T l i) (fun l => T l j) (fun l => small l i)
      (fun l => small l j)).1) (funext fun j =>
        (gramDot_spec cover M (fun l => T l j) c (fun l => small l j) bound).1)

def gramRecover (ks : List κ) (ids : List ι) (M : ℕ) (T : Matrix ι κ ℤ) (c : ι → ℤ) :=
  let z := gram ks ids M T c
  let m := Fintype.card ι
  let w := Elim.detBits (Fintype.card κ) (m*M^2)
  let t := cramerWords ks w z.1 z.2
  ((t.1.1.1.natAbs,fun j => (t.1.2 j).1.natAbs),t.2 + gramFee m ks.length M)

theorem gramRecover_spec (all : ∀ j, j ∈ xs) (cover : ∀ l, l ∈ is)
    (M : ℕ) (T : Matrix ι κ ℤ) (c : ι → ℤ)
    (small : ∀ l j, |T l j| ≤ M) (bound : ∀ l, |c l| ≤ M) :
    let w := Elim.detBits (Fintype.card κ) (Fintype.card ι*M^2)
    let z := recover xs w T c
    gramRecover xs is M T c = (z.1,z.2 + gramFee (Fintype.card ι) xs.length M) := by
  simp only [gramRecover,gram_eq all cover M T c small bound,recover]

#print axioms gramDot_spec
#print axioms gramRecover_spec
end CorrelationClustering.Astra.Exec.Bits
