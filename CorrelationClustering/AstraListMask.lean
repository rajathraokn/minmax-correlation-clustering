import CorrelationClustering.AstraListIndex
import CorrelationClustering.AstraRowKeys

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {ι κ : Type*} [DecidableEq ι] {test : ι → ι → Bool × ℕ} {k : ℕ}

/-- A proposal allocates one cons cell. Rejection restores the old tail.
Membership alone matters, so accepted duplicates need no deletion. -/
def listMeter (ask : List ι → Bool × ℕ) : List ι → List ι → List ι × ℕ
  | [], s => (s,0)
  | j::js, s =>
    let t := j::s
    let a := ask t
    let z := listMeter ask js (if a.1 then t else s)
    (z.1,a.2+1+z.2)

theorem listMeter_spec (ask : List ι → Bool × ℕ) (f : Finset ι → Bool × ℕ) (l u : ℕ)
    (ok : ∀ t : List ι, t.length ≤ l → (ask t).1 = (f t.toFinset).1 ∧
      (ask t).2 ≤ (f t.toFinset).2 + u)
    (js s : List ι) (cap : js.length + s.length ≤ l) :
    let a := listMeter ask js s
    let b := meter f js s.toFinset
    a.1.toFinset = b.1 ∧ a.1.length ≤ l ∧ a.2 ≤ b.2 + js.length*(u+1) := by
  induction js generalizing s with
  | nil => simpa [listMeter,meter] using cap
  | cons j js ih =>
    rw [List.length_cons] at cap
    obtain ⟨eq,le⟩ := ok (j::s) (by simp; omega)
    rw [List.toFinset_cons] at eq le
    let t := if (f (insert j s.toFinset)).1 then j::s else s
    have len : js.length + t.length ≤ l := by unfold t; split <;> first | omega | (rw [List.length_cons]; omega)
    obtain ⟨val,bound,cost⟩ := ih t len
    have set : t.toFinset = if (f (insert j s.toFinset)).1 then insert j s.toFinset else s.toFinset := by
      unfold t; split <;> simp
    rw [set] at val cost
    simp only [listMeter,meter,eq,List.length_cons,Nat.succ_mul]
    exact ⟨val,bound,by unfold t at cost; omega⟩

/-- Cache one membership bit per input row before accessing coefficients. -/
def flags (cmp : ι → ι → Bool × ℕ) (ids s : List ι) :=
  charged ids false fun i => hasKey cmp i s

def flagsFee (l k : ℕ) := l * searchFee l k

theorem flags_spec (ok : KeyCost test k) {ids : List ι} (all : ∀ i, i ∈ ids)
    (s : List ι) (len : s.length ≤ ids.length) :
    (flags test ids s).1 = (fun i => decide (i ∈ s.toFinset)) ∧
    (flags test ids s).2 ≤ flagsFee ids.length k := by
  constructor
  · simp only [flags,charged_eq all]
    funext j
    simp only [(hasKey_spec ok j s).1,List.mem_toFinset]
  · apply charged_cost
    intro i
    apply (hasKey_spec ok i s).2.trans
    unfold searchFee
    gcongr

def signedRow (g : ι → Bool) (x : ι → ℤ) (i : Bool × ι) :=
  if i.1 && g i.2 then x i.2 else -x i.2

def signedTable (g : ι → Bool) (A : Matrix ι κ ℤ) :=
  Matrix.of fun i j => signedRow g (fun l => A l j) i

def keepTable (g : ι → Bool) (A : Matrix ι κ ℤ) :=
  Matrix.of fun i j => if g i then A i j else 0

def keepRhs (g : ι → Bool) (b : ι → ℤ) := fun i => if g i then b i else 0

theorem flag_tables (s : Finset ι) (A : Matrix ι κ ℤ) (b : ι → ℤ) :
    let g := fun i => decide (i ∈ s)
    signedTable g A = -(paired A s) ∧ signedRow g b = -(target b s) ∧
    keepTable g A = mask A s ∧ keepRhs g b = rhs b s := by
  refine ⟨Matrix.ext fun i j => ?_,funext fun i => ?_,Matrix.ext fun i j => ?_,funext fun i => ?_⟩
  · simp only [signedTable,Matrix.of_apply,signedRow,paired,Face.sign,Matrix.neg_apply,
      Bool.and_eq_true,decide_eq_true_eq]
    split <;> simp
  · simp only [signedRow,target,Face.sign,Pi.neg_apply,Bool.and_eq_true,decide_eq_true_eq]
    split <;> simp
  · simp [keepTable,mask]
  · simp [keepRhs,rhs]

#print axioms listMeter_spec
#print axioms flags_spec
#print axioms flag_tables
end CorrelationClustering.Astra.Exec.Bits
