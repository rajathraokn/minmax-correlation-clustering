import Polylog.Enumerate
import Polylog.Recover
import Polylog.Value
import Mathlib.Data.List.FinRange

/-! Feed the finite matrix to the reference solver. Preserve the
constant part of the price to keep the known bound exactly zero. -/
namespace Polylog.Shared.LP
open Finset Exact
variable {V : Type} [DecidableEq V]

def keys (L : Rows V) := (L.flatMap fun r => r.terms.map Prod.snd).dedup
theorem key_iff (L : Rows V) (v) : v ∈ keys L ↔ v ∈ columns L := by
  simp [keys,columns]

def orderKeys (L : Rows V) : List ↥(columns L) :=
  (keys L).attach.map (fun v => ⟨v.val,(key_iff L _).mp v.property⟩)

theorem order_all (L : Rows V) (v : ↥(columns L)) : v ∈ orderKeys L := by
  refine List.mem_map.mpr ⟨⟨v.val,(key_iff L _).mpr v.property⟩,?_,rfl⟩
  exact List.mem_attach ..

def tests (L : Rows V) : List (Row ↥(columns L)) :=
  (List.finRange L.length).map fun i x =>
    (∑ v, matrix L i v * x v) - rhs L i

theorem tests_iff (L : Rows V) (x) : Fits (tests L) x ↔ feasible L x := by
  simp only [Fits,tests,List.forall_mem_map,List.mem_finRange,true_implies,
    sub_nonpos,feasible]

private theorem linear_sum {C : Type} [Fintype C] (c : C → ℚ) :
    Straight (fun x => ∑ j, c j*x j) := by
  intro x y z t
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold shift
  ring

theorem tests_straight (L : Rows V) : ∀ f ∈ tests L, Straight f := by
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  intro x y z t
  have eq := linear_sum (matrix L i) x y z t
  linarith only [eq]

variable (L : Rows V) (p : Aff V)
def totalCost (x : Point ↥(columns (retainPrice L p))) := p.constant + amount L p x

theorem cost_straight : Straight (totalCost L p) := by
  intro x y z t
  have eq : amount L p (shift x y z t) = amount L p x + t*(amount L p y-amount L p z) :=
    linear_sum (fun v : ↥(columns (retainPrice L p)) => coefficient v.val p.terms) x y z t
  unfold totalCost
  rw [eq]
  ring

def optimize :=
  let D := retainPrice L p
  (Exact.solve (orderKeys D) (tests D) (totalCost L p)).map (decode D)

def Result : Option (Memory V) → Prop
  | none => ∀ z, ¬sat z L
  | some z => Minimum L p z

theorem optimize_spec (nn : ∀ z, sat z L → 0 ≤ Aff.eval z p) :
    Result L p (optimize L p) := by
  let D := retainPrice L p
  have low (x) (hx : Fits (tests D) x) : 0 ≤ totalCost L p x := by
    have read_eq : (fun v : ↥(columns D) => read (decode D x) v.val) = x := by
      funext v
      obtain ⟨a,ha⟩ := v
      cases a <;> simp only [read,decode,dite_eq_left ha]
    have ok : sat (decode D x) D :=
      (agrees ..).mpr (by rw [read_eq]; exact (tests_iff ..).mp hx)
    have h := nn _ ((sat_append ..).mp ok).1
    rw [amount_eq,read_eq] at h
    exact h
  have h := Exact.solve_spec _ _ _ (order_all D) (tests_straight D) (cost_straight L p) low
  change Result L p ((Exact.solve (orderKeys D) (tests D) (totalCost L p)).map (decode D))
  cases e : Exact.solve (orderKeys D) (tests D) (totalCost L p) with
  | none =>
    rw [e] at h
    intro z hz
    have hf : sat z D := (sat_append ..).mpr ⟨hz,(sat_le ..).mpr le_rfl⟩
    exact h _ ((tests_iff D _).mpr ((agrees D z).mp hf))
  | some x =>
    rw [e] at h
    obtain ⟨good,best⟩ := h
    apply minimum_of_matrix L p
    refine ⟨(tests_iff ..).mp good,?_⟩
    intro y hy
    exact le_of_add_le_add_left (best y ((tests_iff ..).mpr hy))

end Polylog.Shared.LP
