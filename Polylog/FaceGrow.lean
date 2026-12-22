import Polylog.Rigid

/-! Port the finite equality-selection argument from the previous
CorrelationClustering.Astra.LP.Face.grow_spec in AstraTightRows.lean. -/
namespace Polylog.Exact.Faces
open Finset
variable {ι : Type} [DecidableEq ι]

/-- Test each row once. A successful test permanently fixes that row at
equality, while all original inequalities remain in the system. -/
def grow (ask : Finset ι → Bool) : List ι → Finset ι → Finset ι
  | [], s => s
  | i::is, s => grow ask is (if ask (insert i s) then insert i s else s)

theorem grow_spec (ask : Finset ι → Bool) (P : Finset ι → Prop)
    (test : ∀ s, ask s = true ↔ P s)
    (down : ∀ s t, s ⊆ t → P t → P s) (is : List ι) (s : Finset ι) (hit : P s) :
    let out := grow ask is s
    s ⊆ out ∧ P out ∧ ∀ i ∈ is, P (insert i out) → i ∈ out := by
  induction is generalizing s with
  | nil => simp [grow,hit]
  | cons i is ih =>
    let t := if ask (insert i s) then insert i s else s
    have le : s ⊆ t := by unfold t; split <;> simp
    have ok : P t := by
      unfold t
      split
      · exact (test _).mp (by assumption)
      exact hit
    obtain ⟨sub,pass,maxi⟩ := ih t ok
    refine ⟨le.trans sub,pass,?_⟩
    intro j hj feasible
    rcases List.mem_cons.mp hj with rfl|mem
    · have yes := (test _).mpr (down _ _ (Finset.insert_subset_insert _ (le.trans sub)) feasible)
      apply sub
      simp [t,yes]
    exact maxi j mem feasible

end Polylog.Exact.Faces

/-! The finite reference solver is used only to prove that a
minimum exists. The new implementation will use feasibility tests. -/
namespace Polylog.Exact.Faces
open Finset
variable {I K : Type} {R : I → Row K} {p : Row K}

structure Valid (R : I → Row K) (p : Row K) : Prop where
  rows : ∀ i, Straight (R i)
  price : Straight p
  lower : ∀ x, (∀ i, R i x ≤ 0) → 0 ≤ p x

def Best (R : I → Row K) (p : Row K) (s : Finset (I ⊕ K)) (x : Point K) :=
  Meets R s x ∧ ∀ y, Meets R s y → p x ≤ p y

variable [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (h : Valid R p) {s : Finset (I ⊕ K)}
include h

omit [DecidableEq I] in
theorem Valid.minimum (ex : ∃ x, Meets R s x) : ∃ x, Best R p s x := by
  classical
  let L : List (Row K) := (univ.toList.map R) ++
    s.toList.flatMap fun i => [flag R i,fun x => -flag R i x]
  have iff (x : Point K) : Fits L x ↔ Meets R s x := by
    simp only [L,Fits,Meets,List.forall_mem_append,List.forall_mem_map,
      List.forall_mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_implies,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,neg_nonpos,le_antisymm_iff]
  have all (r) (m : r ∈ L) : Straight r := by
    rcases List.mem_append.mp m with first|second
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
      exact h.rows i
    · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp second
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact flag_straight h.rows i
      · intro x y z t
        dsimp only
        rw [flag_straight h.rows i x y z t]
        ring
  have spec := solve_spec (univ.toList : List K) L p (by simp) all h.price
    (fun x ok => h.lower _ ((iff x).mp ok).1)
  cases eq : solve (univ.toList : List K) L p with
  | none =>
    rw [eq] at spec
    obtain ⟨x,hx⟩ := ex
    exact (spec x ((iff x).mpr hx)).elim
  | some x =>
    rw [eq] at spec
    exact ⟨x,(iff x).mp spec.1,fun y hy => spec.2 y ((iff y).mpr hy)⟩

theorem Valid.attains_rigid (ex : ∃ x, Meets R s x) :
    ∃ t x, s ⊆ t ∧ Best R p s x ∧ Meets R t x ∧ Rigid R t := by
  classical
  obtain ⟨x,ok,low⟩ := h.minimum ex
  let equal := HasCost R p (p x)
  let ask (t) := decide (equal t)
  have spec (t) : ask t = true ↔ equal t := decide_eq_true_iff
  have downwards : ∀ a b, a ⊆ b → equal b → equal a := fun _ _ sub => has_down sub
  let order : List (I ⊕ K) := univ.toList
  let t := grow ask order s
  obtain ⟨sub,att,top⟩ := grow_spec ask equal spec downwards order s ⟨x,ok,rfl⟩
  have rig : Rigid R t := rigid_of_maximal h.rows h.price att
    (fun y hy => low y (down sub hy)) (fun i => top i (by simp [order]))
  obtain ⟨y,hy,eq⟩ := att
  exact ⟨t,y,sub,⟨down sub hy,fun z hz => eq.trans_le (low z hz)⟩,hy,rig⟩

end Polylog.Exact.Faces
