import CorrelationClustering.AstraEliminate
import CorrelationClustering.AstraCutSolver

namespace CorrelationClustering.Astra.LP.Elim
open Matrix
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] {xs : List κ}

/-- Cramer's rule with one pivoted elimination per coordinate. -/
@[noinline] def direction (ks : List κ) (A : Mat κ) (a : κ → ℚ) : (κ → ℚ) × ℕ :=
  let d := determinant ks A
  store ks 0 fun j => d⁻¹ * determinant ks (A.updateCol j a)

theorem direction_eq (all : ∀ i, i ∈ xs) (A : Mat κ) (a : κ → ℚ) :
    (direction xs A a).1 = Cut.direction A a := by
  funext j
  simp only [direction,store_eq all,determinant_eq all,Cut.direction,
    Pi.smul_apply,smul_eq_mul,← cramer_eq_adjugate_mulVec,cramer_apply]

def intDet (ks : List κ) (A : Matrix κ κ ℤ) : ℤ :=
  (determinant ks (A.map (Int.castRingHom ℚ))).num

theorem intDet_eq (all : ∀ i, i ∈ xs) (A : Matrix κ κ ℤ) : intDet xs A = A.det := by
  rw [intDet,determinant_eq all,← show (Int.castRingHom ℚ) A.det =
    (A.map (Int.castRingHom ℚ)).det from (Int.castRingHom ℚ).map_det A]
  rfl

variable [Fintype ι]

def normal (ks : List κ) (T : Matrix ι κ ℤ) (c : ι → ℤ) : ℕ × (κ → ℕ) :=
  let G := Tᵀ * T
  let v := Tᵀ *ᵥ c
  ((intDet ks G).natAbs,(store ks 0 fun j => (intDet ks (G.updateCol j v)).natAbs).1)

/-- This also covers singular systems tested on unsuccessful budgets. -/
theorem normal_eq (all : ∀ i, i ∈ xs) (T : Matrix ι κ ℤ) (c : ι → ℤ) :
    normal xs T c = Face.normal T c := by
  simp only [normal,Face.normal,store_eq all,intDet_eq all,← cramer_eq_adjugate_mulVec]
  rfl

/-- Cache the new matrix, direction and center at each step. -/
def advance (ks : List κ) (S : Cut.State κ) (a : Cut.Vec κ) : Cut.State κ :=
  let v := (direction ks S.P a).1
  let f := Cut.factor (a ⬝ᵥ v)
  let t := Cut.step (Fintype.card κ)
  ⟨(table ks (Cut.narrow S.P (f • a) t)).1,(store ks 0 (S.c + t • (f • v))).1⟩

theorem advance_eq (all : ∀ i, i ∈ xs) (S : Cut.State κ) (a : Cut.Vec κ) :
    advance xs S a = Cut.advance S a := by
  simp only [advance,direction_eq all,table_eq all,store_eq all,Cut.advance]

def loop (ks : List κ) (sep : Cut.Vec κ → Option (Cut.Vec κ)) :
    ℕ → Cut.State κ → Option (Cut.Vec κ)
  | 0, _ => none
  | k+1, S =>
    match sep S.c with
    | none => some S.c
    | some a => if a = 0 then none else loop ks sep k (advance ks S a)

theorem loop_eq (all : ∀ i, i ∈ xs) (sep : Cut.Vec κ → Option (Cut.Vec κ))
    (k : ℕ) (S : Cut.State κ) : loop xs sep k S = Cut.loop sep k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih => cases h : sep S.c <;> simp only [loop,Cut.loop,h,advance_eq all,ih]

def weak (ks : List κ) (is : List ι) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) :=
  let m := Fintype.card ι
  let n := Fintype.card κ
  loop ks (Cut.separate A b (weakPrecision m n M) is)
    (Cut.fuel n (Cut.radiusDen m n M)) (Cut.start κ)

theorem weak_eq (all : ∀ i, i ∈ xs) (is : List ι) :
    weak xs is = Cut.searchWeak (κ := κ) is := by
  funext A b M
  exact loop_eq all _ _ _

variable [DecidableEq ι]

def solve (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) :=
  let ask := Face.query A b M (weak ks ([false,true].product is))
  let s := Face.grow ask is ∅
  normal ks (Face.mask A s) (Face.rhs b s)

theorem solve_eq (all : ∀ i, i ∈ xs) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ)
    (is : List ι) : solve xs A b M is =
      Face.solve A b M (Cut.searchWeak ([false,true].product is)) is := by
  simp only [solve,Face.solve,weak_eq all,normal_eq all]

#print axioms direction_eq
#print axioms normal_eq
#print axioms loop_eq
#print axioms solve_eq
end CorrelationClustering.Astra.LP.Elim

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V]

def keys (xs : List V) (r : ℕ) : List (Vars xs r) :=
  (columns xs r).attach.map fun i => ⟨i.1,List.mem_toFinset.mpr i.2⟩

theorem keys_all (xs : List V) (r : ℕ) (j : Vars xs r) : j ∈ keys xs r :=
  List.mem_map.mpr ⟨⟨j.1,List.mem_toFinset.mp j.2⟩,List.mem_attach _ _,rfl⟩

def pivotRoutine (xs : List V) (r : ℕ) : Routine xs r :=
  let ks := keys xs r
  fun rs => packPoint xs r (Elim.solve ks (dense xs r rs) (right rs) (height xs.length)
    (indices rs))

theorem pivotRoutine_eq (xs : List V) (r : ℕ) :
    pivotRoutine xs r = fromWeak xs r (cuts xs r) := by
  funext rs
  simp only [pivotRoutine,Elim.solve_eq (keys_all xs r),fromWeak,cuts]

def pivotCluster {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : Fin n → Fin n :=
  (checked (pivotRoutine (List.finRange n) r) G.pos G.neg).1

theorem pivotCluster_eq {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    pivotCluster G r = cluster G r := by
  rw [pivotCluster,pivotRoutine_eq]
  rfl

theorem pivot_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    (G.maxCost (pivotCluster G r) : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q := by
  simp only [pivotCluster_eq]
  exact deterministic_fin G ε he q

#print axioms pivotCluster_eq
#print axioms pivot_fin
end CorrelationClustering.Astra.Exec
