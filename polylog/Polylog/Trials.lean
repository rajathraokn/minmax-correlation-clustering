import Polylog.JointInput
import Polylog.BudgetLog

namespace Polylog.Fund
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b : ℕ) (pos : 0 < b)

def testOnce (sz : 0 < G.verts.card) (pos : 0 < b) (j : ℕ) :=
  let D := (Compute.packageAt G b j sz pos).val
  (D.rootRun G j).map (fun _ => Blueprint.extract (Machine.plan G b j) D.data)

def solveLog (pos : 0 < b) : Option (V → ℕ) × List ℕ :=
  if empty : G.verts.card = 0 then (some (fun _ => 0),[])
  else Budget.runLog (testOnce G b (Nat.pos_of_ne_zero empty) pos) (hi G)

attribute [local irreducible] Shared.LP.Model.run Reader.walk Lookup.pick Store.step

theorem solveLog_spec :
    let z := solveLog G b pos
    z.1 = solve G b pos ∧ z.2.length ≤ Nat.clog 2 (hi G+1)+1 ∧ ∀ j ∈ z.2, j ≤ hi G := by
  by_cases empty : G.verts.card = 0
  · simp [solveLog,solve,empty]
  simp only [solveLog,solve,dite_eq_right empty]
  exact Budget.runLog_spec (testOnce G b (Nat.pos_of_ne_zero empty) pos) (hi G)

omit [Fintype V] [LinearOrder V] [DecidableRel G.hard] in
theorem trial_bits {k : ℕ} (h : InputHeight G k) :
    Nat.clog 2 (hi G+1) ≤ endDigits G k+1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_succ]
  have low : 1 ≤ 2^endDigits G k := one_le_pow₀ (by decide)
  have := h.hi_bound
  omega

theorem trial_bound {k : ℕ} (h : InputHeight G k) :
    let calls := (solveLog G b pos).2
    calls.length ≤ endDigits G k+2 ∧
    (∀ j ∈ calls, j ≤ hi G ∧ Height (endDigits G k) (j/den G)) ∧
    calls.length * (chooseScale G.verts.card b).fuel ≤
      (endDigits G k+2) * (16*G.verts.card^2)^(28*(2^b+150)+5) := by
  obtain ⟨_,len,mem⟩ := solveLog_spec G b pos
  have bound := len.trans (Nat.succ_le_succ (trial_bits G h))
  refine ⟨bound,fun j m => ⟨mem j m,h.budget (mem j m)⟩,?_⟩
  by_cases empty : G.verts.card = 0
  · simp [solveLog,empty]
  exact Nat.mul_le_mul bound (Work.sweep_bound (Nat.pos_of_ne_zero empty) pos)

end Polylog.Fund
