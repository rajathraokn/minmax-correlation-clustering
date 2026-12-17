import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CorrelationClustering.Astra.LP.Elim
open Matrix
variable {κ : Type*} [DecidableEq κ]

abbrev Mat (κ : Type*) := Matrix κ κ ℚ

/-- Turn column i into a unit column by adding multiples of row i. -/
def weights (A : Mat κ) (i j : κ) := ((1 : Mat κ) j i - A j i) / A i i

def clearCol (A : Mat κ) (i : κ) : Mat κ :=
  of fun j k => A j k + weights A i j * A i k

theorem unit_col (A : Mat κ) (i : κ) (nz : A i i ≠ 0) (j : κ) :
    clearCol A i j i = (1 : Mat κ) j i := by
  simp only [clearCol,of_apply,weights,div_mul_cancel₀ _ nz]
  ring

variable [Fintype κ]
theorem det_clear (A : Mat κ) (i : κ) (nz : A i i ≠ 0) :
    A i i * (clearCol A i).det = A.det := by
  let e : κ → ℚ := Pi.single i 1
  have eq : clearCol A i =
      (1 + replicateCol Unit (weights A i) * replicateRow Unit e) * A := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,← replicateRow_vecMul]
    ext j k
    simp [e,clearCol,mul_apply]
  rw [eq,det_mul,det_one_add_replicateCol_mul_replicateRow,← mul_assoc]
  simp only [e,single_dotProduct,one_mul,weights,one_apply_eq]
  field_simp

def sweep (A : Mat κ) (i : κ) : Mat κ := (clearCol (clearCol A i)ᵀ i)ᵀ

theorem det_sweep (A : Mat κ) (i : κ) (nz : A i i ≠ 0) :
    A i i * (sweep A i).det = A.det := by
  have one : (clearCol A i)ᵀ i i = 1 := by simp [unit_col A i nz]
  have h := det_clear (clearCol A i)ᵀ i (by rw [one]; decide)
  rw [one,one_mul,det_transpose] at h
  rw [sweep,det_transpose,h,det_clear A i nz]

omit [Fintype κ] in
theorem sweep_apply (A : Mat κ) (i : κ) (nz : A i i ≠ 0) (j k : κ) :
    sweep A i j k = if j = i then (1 : Mat κ) i k else clearCol A i j k := by
  by_cases e : j = i
  · subst j
    have one : (clearCol A i)ᵀ i i = 1 := by simp [unit_col A i nz]
    simp [sweep,unit_col _ _ (show (clearCol A i)ᵀ i i ≠ 0 by rw [one]; decide),
      Matrix.one_apply,eq_comm]
  · simp only [sweep,transpose_apply,clearCol,of_apply,if_neg e]
    change _ + _ * (clearCol A i j i) = _
    rw [unit_col A i nz,one_apply_ne e,mul_zero,add_zero]

#print axioms det_sweep

section Storage
variable {α : Type*}

def read (x : κ) (d : α) : List (κ × α) → α
  | [] => d
  | (k,v) :: xs => if k = x then v else read x d xs

/-- Build the table before returning the lookup function. -/
@[noinline] def store (xs : List κ) (d : α) (f : κ → α) : (κ → α) × ℕ :=
  let t := xs.map fun k => (k,f k)
  (fun x => read x d t,t.length)

omit [Fintype κ] in
theorem store_eq {xs : List κ} (all : ∀ i, i ∈ xs) (d : α) (f : κ → α) :
    (store xs d f).1 = f := by
  funext x
  have hx := all x
  clear all
  dsimp only [store]
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : y = x
    · simp [read,h]
    · simp [read,h,ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))]

/-- Return the number of cells together with the lookup function.
The pair keeps the fill separate from subsequent reads. -/
@[noinline] def table (xs : List κ) (A : Mat κ) : Mat κ × ℕ :=
  let t := store xs ((fun _ => 0),0) fun j => store xs 0 (A j)
  (of (fun i => (t.1 i).1),t.2 * xs.length)

omit [Fintype κ] in
theorem table_size (xs : List κ) (A : Mat κ) : (table xs A).2 = xs.length ^ 2 := by
  simp [table,store,sq]

omit [Fintype κ] in
theorem table_eq {xs : List κ} (all : ∀ i, i ∈ xs) (A : Mat κ) : (table xs A).1 = A := by
  simp only [table,store_eq all]
  rfl
end Storage

/-- The pivot rows and columns already processed are isolated. -/
def Fixed (A : Mat κ) (k : κ) : Prop :=
  (∀ j, A k j = (1 : Mat κ) k j) ∧ (∀ j, A j k = (1 : Mat κ) j k)

omit [Fintype κ] in
theorem fixed_sweep (A : Mat κ) (i : κ) (nz : A i i ≠ 0) :
    Fixed (sweep A i) i := by
  constructor
  · intro j; rw [sweep_apply _ _ nz,if_pos rfl]
  · intro j
    rw [sweep_apply _ _ nz,unit_col A i nz]
    split
    · subst j; rfl
    · rfl

omit [Fintype κ] in
theorem keep_sweep (A : Mat κ) (i k : κ) (nz : A i i ≠ 0) (e : k ≠ i)
    (h : Fixed A k) : Fixed (sweep A i) k := by
  constructor
  · intro j
    rw [sweep_apply _ _ nz,if_neg e]
    simp [clearCol,weights,h.1,one_apply_ne e]
  · intro j
    rw [sweep_apply _ _ nz]
    split
    · subst j; rfl
    · simp [clearCol,h.2,one_apply_ne e.symm]

def exchange (A : Mat κ) (i j : κ) := A.submatrix (Equiv.swap i j) id

omit [Fintype κ] in
theorem keep_exchange (A : Mat κ) (i j k : κ) (nz : A j i ≠ 0) (e : k ≠ i)
    (h : Fixed A k) : Fixed (exchange A i j) k := by
  have ne : k ≠ j := by rintro rfl; exact nz ((h.1 i).trans (one_apply_ne e))
  have stay := Equiv.swap_apply_of_ne_of_ne e ne
  constructor
  · intro l; simpa [exchange,stay] using h.1 l
  · intro l
    simp only [exchange,submatrix_apply,id_eq,h.2,Matrix.one_apply]
    have iff : Equiv.swap i j l = k ↔ l = k := by
      conv_lhs => rhs; rw [← stay]
      exact (Equiv.swap i j).injective.eq_iff
    simp [iff]

def parity (i j : κ) : ℚ := if i = j then 1 else -1

theorem det_exchange (A : Mat κ) (i j : κ) :
    parity i j * (exchange A i j).det = A.det := by
  by_cases e : i = j
  · subst j; simp [parity,exchange]
  · rw [exchange,det_permute,Equiv.Perm.sign_swap e]
    simp [parity,e]

/-- At most one recursive determinant call per list entry. -/
def run (xs : List κ) : List κ → Mat κ → ℚ
  | [], _ => 1
  | i::is, A =>
    match xs.find? (fun j => decide (A j i ≠ 0)) with
    | none => 0
    | some j =>
      let B := exchange A i j
      parity i j * (B i i * run xs is (table xs (sweep B i)).1)

theorem run_spec {xs : List κ} (all : ∀ i, i ∈ xs) (is : List κ) (A : Mat κ)
    (done : ∀ k, k ∉ is → Fixed A k) : run xs is A = A.det := by
  induction is generalizing A with
  | nil =>
    have e : A = 1 := Matrix.ext fun i j => (done i (by simp)).1 j
    rw [run,e,det_one]
  | cons i is ih =>
    rw [run]
    split
    next h =>
      rw [List.find?_eq_none] at h
      exact (det_eq_zero_of_column_eq_zero i (fun j => by simpa using h j (all j))).symm
    next j h =>
      have nz : A j i ≠ 0 := by simpa using List.find?_some h
      have pivot : exchange A i j i i ≠ 0 := by simpa [exchange] using nz
      have keep (k : κ) (hk : k ∉ is) : Fixed (sweep (exchange A i j) i) k := by
        by_cases e : k = i
        · subst k; exact fixed_sweep _ _ pivot
        exact keep_sweep _ _ _ pivot e (keep_exchange _ _ _ _ nz e
          (done k (by simp [e,hk])))
      simp only [table_eq all,ih _ keep,det_sweep _ _ pivot,det_exchange]

def determinant (xs : List κ) (A : Mat κ) := run xs xs (table xs A).1

theorem determinant_eq {xs : List κ} (all : ∀ i, i ∈ xs) (A : Mat κ) :
    determinant xs A = A.det := by
  rw [determinant,table_eq all]
  exact run_spec all _ _ (fun k hk => (hk (all k)).elim)

#print axioms determinant_eq
end CorrelationClustering.Astra.LP.Elim
