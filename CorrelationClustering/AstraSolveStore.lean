import CorrelationClustering.AstraCramerSolve
import CorrelationClustering.AstraCutStore

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face Matrix
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] [DecidableEq ι] [Fintype ι]
  {ks : List κ} {cmp : κ → κ → Bool × ℕ} {k : ℕ}

def growStore (ks : List κ) (cmp : κ → κ → Bool × ℕ) (A : Matrix ι κ ℤ)
    (b : ι → ℤ) (M : ℕ) (is : List ι) : List ι → Finset ι → ℕ
  | [], _ => 0
  | j::js, s =>
    let t := insert j s
    let yes := query A b M (Elim.weak ks ([false,true].product is)) t
    cutStore ks cmp M (filterRows A b M is t) (steps ι κ M) 0 (Cut.start κ) +
      growStore ks cmp A b M is js (if yes then t else s)

theorem growStore_le (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k) (A : Matrix ι κ ℤ)
    (b : ι → ℤ) (M : ℕ) (is js : List ι) (s : Finset ι) (u : ℕ)
    (path : Queries ks A b M is) (cap : Limits (Fintype.card ι) (Fintype.card κ) M u) :
    growStore ks cmp A b M is js s ≤ 5 * (Elim.growCost ks A b M is js s * fee u) := by
  have fit (i : ℕ) (hi : i ≤ 0+steps ι κ M) :
      Cut.centerBits (Fintype.card κ) M i ≤ u ∧ Cut.dirBits (Fintype.card κ) M i ≤ u := by
    have le := cap i (by simpa only [zero_add,steps,allowance,Fintype.card_prod,Fintype.card_bool] using hi)
    unfold solverBits at le
    omega
  induction js generalizing s with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    rw [growStore,Elim.growCost,add_mul,mul_add]
    exact Nat.add_le_add (cutStore_le all ok M _ _ _ u _ (path (insert j s)) fit) (ih _)

def solveStore (ks : List κ) (cmp : κ → κ → Bool × ℕ) (A : Matrix ι κ ℤ)
    (b : ι → ℤ) (M : ℕ) (is : List ι) :=
  let s := grow (query A b M (Elim.weak ks ([false,true].product is))) is ∅
  let T := mask A s
  let c := rhs b s
  let w := Elim.detBits (Fintype.card κ) (Fintype.card ι * M^2)
  growStore ks cmp A b M is is ∅ + systemStore ks cmp w
    ((Tᵀ*T).map (Int.castRingHom ℚ)) (fun j => ((Tᵀ *ᵥ c) j : ℚ))

theorem solveStore_le (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k) (A : Matrix ι κ ℤ)
    (b : ι → ℤ) (M : ℕ) (is : List ι) (u : ℕ) (path : Queries ks A b M is)
    (sys : ∀ s : Finset ι,
      let T := mask A s
      let c := rhs b s
      Elim.Systems ks (Elim.detBits (Fintype.card κ) (Fintype.card ι * M^2))
        ((Tᵀ*T).map (Int.castRingHom ℚ)) (fun j => ((Tᵀ *ᵥ c) j : ℚ)))
    (cap : Limits (Fintype.card ι) (Fintype.card κ) M u) :
    solveStore ks cmp A b M is ≤ 5 * (Elim.solveCost ks A b M is * fee u) := by
  have bound : Elim.detBits (Fintype.card κ) (Fintype.card ι * M^2) ≤ u :=
    (Nat.le_add_left _ _).trans (cap 0 (Nat.zero_le _))
  simp only [solveStore,Elim.solveCost,add_mul,mul_add]
  exact Nat.add_le_add (growStore_le all ok A b M is is ∅ u path cap)
    ((systemStore_le all ok (sys _) bound).trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 5)))

#print axioms growStore_le
#print axioms solveStore_le
end CorrelationClustering.Astra.Exec.Bits
