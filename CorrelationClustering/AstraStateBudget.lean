import CorrelationClustering.AstraStateStream
import CorrelationClustering.AstraLivePacket

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] [DecidableEq ι] [Fintype ι]

def stateGrow (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) :
    List ι → Finset ι → ℕ
  | [], _ => 0
  | j::js, s =>
    let t := insert j s
    let yes := query A b M (Elim.weak ks ([false,true].product is)) t
    statePath ks (2*is.length) (filterRows A b M is t) (steps ι κ M) (Cut.start κ) +
      stateGrow ks A b M is js (if yes then t else s)

theorem stateGrow_le (ks : List κ) (A : Matrix ι κ ℤ)
    (b : ι → ℤ) (M : ℕ) (is js : List ι) (s : Finset ι) (u : ℕ)
    (path : Queries ks A b M is) (cap : Limits (Fintype.card ι) (Fintype.card κ) M u) :
    stateGrow ks A b M is js s ≤
      js.length*((steps ι κ M+1)*stateBound ks.length (2*is.length) u) := by
  have fit (i : ℕ) (hi : i ≤ 0+steps ι κ M) :
      Cut.centerBits (Fintype.card κ) M i ≤ u ∧ Cut.inputBits (Fintype.card κ) M i ≤ u := by
    have le := cap i (by simpa only [zero_add,steps,allowance,Fintype.card_prod,Fintype.card_bool] using hi)
    unfold solverBits at le
    omega
  induction js generalizing s with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    rw [stateGrow,List.length_cons,Nat.succ_mul js.length,add_comm (js.length*_)]
    exact Nat.add_le_add (statePath_le ks _ M _ _ _ u _ (path (insert j s)) fit) (ih _)

open Rate in
theorem state_power {m l t H : ℕ} (big : 4096 ≤ H) (hm : m ≤ H) (hl : l ≤ H) (ht : t ≤ H) :
    m*((t+1)*stateBound l (2*m) (H^30)) ≤ H^125 := by
  have two : 2 ≤ H := by omega
  have three := small (show 3 ≤ H by omega)
  have c := small (show 512 ≤ H by omega)
  have one : 1 ≤ H^0 := by simp
  have w := le_refl (H^30)
  have price := Rate.plus two (Rate.plus two
    (Rate.times three (Rate.times c (raise (Rate.plus two (Rate.times three w) one) 3)))
    (Rate.plus two w one)) one
  have loads := Rate.plus two (Rate.times (Rate.times (small two) (small hm))
    (Rate.plus two (Rate.times (small two) (small hl)) one)) (small hl)
  have state := Rate.plus two (Rate.times (raise (small hl) 2) price)
    (Rate.times (Rate.plus two loads one) (Rate.times (small hl) price))
  have cost := Rate.times (small hm) (Rate.times (Rate.plus two (small ht) one) state)
  exact cost.trans (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms stateGrow_le
#print axioms state_power
end CorrelationClustering.Astra.Exec.Bits
