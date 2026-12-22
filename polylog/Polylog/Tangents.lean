import Polylog.Unified

/-! One common optimizer for both projections. The data rows live in
slot zero, and slot one contains one epigraph variable per active
coordinate. No other variable enters the objective. -/
namespace Polylog.Shared.LP
open Finset Grid Aff
variable {V I : Type}

def addTerms (f : I → Aff V) : List I → Aff V
  | [] => lit 0
  | i :: l => (f i).add (addTerms f l)

theorem eval_terms (z : Memory V) (f : I → Aff V) (l : List I) :
    eval z (addTerms f l) = (l.map fun i => eval z (f i)).sum := by
  induction l with
  | nil => simp [addTerms]
  | cons i l ih => simp [addTerms,ih]

structure Model (V I : Type) where
  rows : Rows V
  coord : I → Aff V
  order : List I

namespace Model
variable [DecidableEq I] (D : Model V I)
def active := D.order.toFinset
def q (i : I) := Aff.mass (V := V) (slot 1 (D.order.idxOf i))
def price := addTerms D.q D.order.dedup
def slack (z : Memory V) (i : I) := eval z (D.q i)
def value (z : Memory V) (i : I) := eval z (D.coord i)
def point (z : Memory V) := D.value (z ∘ slot 0)

def tangent (m : ℕ) (i : I) (j : ℕ) :=
  let a := (j:ℚ)/m
  leRow ((times (2*a) ((D.coord i).move (slot 0))).sub (lit (a^2))) (D.q i)

def build (m : ℕ) :=
  move (slot 0) D.rows ++ D.order.flatMap fun i =>
    (List.range (m+1)).flatMap (D.tangent m i)

theorem objective (z : Memory V) : eval z D.price = ∑ i ∈ D.active, D.slack z i := by
  rw [price,eval_terms,← List.sum_toFinset _ (List.nodup_dedup _)]
  simp [active,slack]

theorem tangent_iff (z : Memory V) (m : ℕ) (i : I) (j : ℕ) :
    sat z (D.tangent m i j) ↔ line m j (D.point z i) ≤ D.slack z i := by
  simp only [tangent,sat_le,eval_sub,eval_times,eval_lit,eval_move,line,point,value,slack]

theorem sat_iff (z : Memory V) (m : ℕ) :
    sat z (D.build m) ↔ sat (z ∘ slot 0) D.rows ∧
      Above D.active m (D.point z) (D.slack z) := by
  rw [build,sat_append,sat_move]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi j hj
    apply (D.tangent_iff z m i j).mp
    intro a ha
    exact h a (List.mem_flatMap.mpr ⟨i,List.mem_toFinset.mp hi,
      List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),ha⟩⟩)
  · intro h a ha
    obtain ⟨i,hi,rest⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp rest
    exact (D.tangent_iff z m i j).mpr
      (h i (List.mem_toFinset.mpr hi) j (Nat.le_of_lt_succ (List.mem_range.mp hj))) a mem

def fill (x : Memory V) (r : I → ℚ) : Memory V
  | 0 => x 0
  | 1 => x 0
  | n+2 =>
    let p := Nat.unpair n
    if p.1 = 0 then x p.2 else
      ⟨((D.order[p.2]?).map r).getD 0,fun _ _ => 0⟩

omit [DecidableEq I] in
theorem data_eq (x : Memory V) (r : I → ℚ) : D.fill x r ∘ slot 0 = x := by
  funext k
  simp [fill,slot]

theorem slack_eq (x : Memory V) (r : I → ℚ) {i : I} (hi : i ∈ D.active) :
    D.slack (D.fill x r) i = r i := by
  have get : D.order[D.order.idxOf i]? = some i :=
    List.getElem?_idxOf (List.mem_toFinset.mp hi)
  simp [slack,q,slot,fill,get]

end Model
end Polylog.Shared.LP
