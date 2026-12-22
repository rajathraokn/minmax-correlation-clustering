import Polylog.SavedBird
import Polylog.BoxCalls

namespace Polylog.Exact.SavedBird
open Matrix
variable {I K : Type} (ks : List K)

def eval (A : Matrix K K ℤ) := det ks.length (A.submatrix ks.get ks.get).toArray

theorem eval_eq [DecidableEq K] [Fintype K] (bij : Function.Bijective ks.get)
    (A : Matrix K K ℤ) : eval ks A = A.det :=
  (det_correct _).trans (Matrix.det_submatrix_equiv_self (Equiv.ofBijective ks.get bij) A)

variable [Fintype I] [DecidableEq K]

def solve (T : Matrix I K ℤ) (c : I → ℤ) : K → ℚ :=
  let G := Tᵀ * T
  let b := Tᵀ *ᵥ c
  let d := eval ks G
  fun j => (eval ks (G.updateCol j b) : ℚ) / d

theorem solve_eq [Fintype K] (bij : Function.Bijective ks.get)
    (T : Matrix I K ℤ) (c : I → ℤ) : solve ks T c = Gram.recover T c := by
  funext j
  simp only [solve,Gram.recover,Matrix.cramer_apply,eval_eq ks bij]

end Polylog.Exact.SavedBird

namespace Polylog.Shared.LP.Model
open Exact
open Exact.UnitBox (Word)
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

def recoverByBird (s : Finset (D.Id m ⊕ D.Col m)) :=
  SavedBird.solve (orderKeys (D.dataRows m)) ((D.integral m).matrix s) ((D.integral m).target s)

theorem recoverByBird_eq : D.recoverByBird m = (D.integral m).recover := by
  funext s
  exact SavedBird.solve_eq _ (D.key_bijective m) _ _

variable (run : UnitBox.Question → Bool)

/-- Only the decision procedure is a parameter. -/
def runBox :=
  (((D.logCalls m run).1.map (D.recoverByBird m)).map
    (decode (D.dataRows m))).map D.output

theorem runBox_spec {K : Set (I → ℚ)} (p : Projects D.active K D.rows D.value)
    (ok : ∀ q, run q = true ↔ UnitBox.Feasible q) :
    Decision D.active m K (D.runBox m run) := by
  rw [runBox,D.recoverByBird_eq]
  exact D.correct m p (D.logCalls_spec m run ok)

def reader (f : Word → Word) (q : UnitBox.Question) := decide (f (UnitBox.encode q) = [true])

theorem runWords_spec {K : Set (I → ℚ)} (p : Projects D.active K D.rows D.value)
    {f : Word → Word} (ok : UnitBox.Decides f) :
    Decision D.active m K (D.runBox m (reader f)) :=
  D.runBox_spec m _ p (fun q => by rw [reader,decide_eq_true_iff,ok q])

end Polylog.Shared.LP.Model
