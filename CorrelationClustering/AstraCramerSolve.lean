import CorrelationClustering.AstraCramerLoop

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face Matrix
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] [DecidableEq ι] [Fintype ι]
  {xs : List κ}

def allowance (m p M : ℕ) := Cut.fuel p (Cut.radiusDen (2*m) p M)

def steps (ι κ : Type*) [Fintype ι] [Fintype κ] (M : ℕ) :=
  Cut.fuel (Fintype.card κ) (Cut.radiusDen (Fintype.card (Bool × ι)) (Fintype.card κ) M)

def filterRows (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) (s : Finset ι) :=
  Cut.separate (-(paired A s)) (-(target b s))
    (weakPrecision (Fintype.card (Bool × ι)) (Fintype.card κ) M) ([false,true].product is)

def meter (ans : Finset ι → Bool × ℕ) : List ι → Finset ι → Finset ι × ℕ
  | [], s => (s,0)
  | j::js, s =>
    let t := insert j s
    let a := ans t
    let rest := meter ans js (if a.1 then t else s)
    (rest.1,a.2+rest.2)

def question (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι)
    (t : Finset ι) : Bool × ℕ :=
  let ans := runCuts ks M (filterRows A b M is t) (steps ι κ M) 0 (Cut.start κ)
  (ans.1.isSome,ans.2)

def commits (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) :=
  meter (question ks A b M is)

def Limits (m p M u : ℕ) :=
  ∀ i ≤ allowance m p M, solverBits m p M i ≤ u

def Queries (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) :=
  ∀ s, Elim.Stages ks M (filterRows A b M is s)
    (steps ι κ M) 0 (Cut.start κ)

omit [DecidableEq κ] [DecidableEq ι] in
theorem capacity (M u : ℕ) (cap : Limits (Fintype.card ι) (Fintype.card κ) M u)
    (i : ℕ) (hi : i ≤ 0+steps ι κ M) : Cut.dirBits (Fintype.card κ) M i ≤ u := by
  have le := cap i (by simpa only [zero_add,steps,allowance,Fintype.card_prod,Fintype.card_bool] using hi)
  unfold solverBits at le
  omega

theorem question_spec (all : ∀ j, j ∈ xs) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ)
    (is : List ι) (t : Finset ι) (u : ℕ) (path : Queries xs A b M is)
    (cap : Limits (Fintype.card ι) (Fintype.card κ) M u) :
    (question xs A b M is t).1 = query A b M (Elim.weak xs ([false,true].product is)) t ∧
    (question xs A b M is t).2 ≤
      Elim.cutCost xs (filterRows A b M is t) (steps ι κ M) (Cut.start κ) * price u := by
  obtain ⟨eq,le⟩ := runCuts_spec all M _ _ 0 u (Cut.start κ) (path t) (capacity M u cap)
  exact ⟨congrArg Option.isSome eq,le⟩

theorem meter_spec (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is js : List ι)
    (s : Finset ι) (u : ℕ) (ans : Finset ι → Bool × ℕ)
    (ok : ∀ t, (ans t).1 = query A b M (Elim.weak xs ([false,true].product is)) t ∧
      (ans t).2 ≤ Elim.cutCost xs (filterRows A b M is t) (steps ι κ M) (Cut.start κ) * price u) :
    let ask := query A b M (Elim.weak xs ([false,true].product is))
    (meter ans js s).1 = grow ask js s ∧
    (meter ans js s).2 ≤ Elim.growCost xs A b M is js s * price u := by
  intro ask
  induction js generalizing s with
  | nil => simp [meter,grow,Elim.growCost]
  | cons j js ih =>
    obtain ⟨yes,le⟩ := ok (insert j s)
    obtain ⟨out,cost⟩ := ih (if ask (insert j s) then insert j s else s)
    simp only [meter,grow,Elim.growCost,yes,add_mul]
    exact ⟨out,Nat.add_le_add le cost⟩

def solveBinary (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) :=
  let z := commits ks A b M is is ∅
  let w := Elim.detBits (Fintype.card κ) (Fintype.card ι * M^2)
  let r := recover ks w (mask A z.1) (rhs b z.1)
  (r.1,z.2+r.2)

theorem solveBinary_spec (all : ∀ j, j ∈ xs) (A : Matrix ι κ ℤ) (b : ι → ℤ)
    (M : ℕ) (is : List ι) (u : ℕ) (path : Queries xs A b M is)
    (systems : ∀ s : Finset ι,
      let T := mask A s
      let c := rhs b s
      Elim.Systems xs (Elim.detBits (Fintype.card κ) (Fintype.card ι * M^2))
        ((Tᵀ*T).map (Int.castRingHom ℚ)) (fun j => ((Tᵀ *ᵥ c) j : ℚ)))
    (cap : Limits (Fintype.card ι) (Fintype.card κ) M u) :
    (solveBinary xs A b M is).1 = Elim.solve xs A b M is ∧
    (solveBinary xs A b M is).2 ≤ Elim.solveCost xs A b M is * price u := by
  obtain ⟨eq,le⟩ := meter_spec A b M is is ∅ u _ (question_spec all A b M is · u path cap)
  have bound : Elim.detBits (Fintype.card κ) (Fintype.card ι * M^2) ≤ u :=
    (Nat.le_add_left _ _).trans (cap 0 (Nat.zero_le _))
  have recovery (s : Finset ι) := recover_eq all _ _ (systems s)
  simp only [solveBinary,commits,eq,recovery,Elim.solve,Elim.solveCost,add_mul]
  exact ⟨trivial,Nat.add_le_add le (Nat.mul_le_mul_left _
    ((fee_mono bound).trans (Nat.le_add_right _ _)))⟩

#print axioms question_spec
#print axioms meter_spec
#print axioms solveBinary_spec
end CorrelationClustering.Astra.Exec.Bits
