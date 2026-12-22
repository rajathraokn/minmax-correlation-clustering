import Polylog.FaceGrow
import Polylog.ObjectiveGap

namespace Polylog.Exact.Faces
open Finset
variable {I K : Type} {R : I → Row K} {p : Row K} {D B : ℕ}

abbrev Queries (I K : Type) := Finset (I ⊕ K) → ℕ → Bool

def Tests (R : I → Row K) (p : Row K) (D : ℕ) (ask : Queries I K) :=
  ∀ s j, ask s j = true ↔ ∃ x, Meets R s x ∧ p x*(D:ℚ)^2 ≤ j

/-- Only need a bound at points uniquely fixed by the selected equations. -/
def Bounded (R : I → Row K) (p : Row K) (D B : ℕ) :=
  ∀ s, Rigid R s → ∀ x, Meets R s x → (p x).den ≤ D ∧ p x ≤ (B:ℚ)

def probe (ask : Queries I K) (j : ℕ) : Option Unit :=
  if ask ∅ j then some () else none

def locate (ask : Queries I K) (cap : ℕ) : Option ℕ :=
  (probe ask cap).map fun w => (Budget.search (probe ask) (Nat.clog 2 (cap+1)) 0 cap w).1

theorem probe_iff {ask : Queries I K} (j : ℕ) :
    probe ask j = some () ↔ ask ∅ j = true := by simp [probe]

theorem locate_exact {ask : Queries I K} (test : Tests R p D ask) {x : Point K}
    (best : Best R p ∅ x) (le : p x ≤ (B:ℚ)) :
    locate ask (B*D^2) = some (threshold D (p x)) := by
  let cap := B*D^2
  have above : probe ask cap = some () := (probe_iff cap).mpr
    ((test ∅ cap).mpr ⟨x,best.1,by
      unfold cap
      push_cast
      exact mul_le_mul_of_nonneg_right le (sq_nonneg _)⟩)
  have rejected (k) (e : probe ask k = none) : k < threshold D (p x) := by
    by_contra! h
    have a : p x*(D:ℚ)^2 ≤ k := Nat.ceil_le.mp h
    have yes := (probe_iff k).mpr ((test ∅ k).mpr ⟨x,best.1,a⟩)
    rw [yes] at e
    contradiction
  let z := Budget.search (probe ask) (Nat.clog 2 (cap+1)) 0 cap ()
  have got : probe ask z.1 = some () ∧ z.1 ≤ threshold D (p x) :=
    Budget.solve above _ rejected
  obtain ⟨y,hy,low⟩ := (test ∅ z.1).mp ((probe_iff _).mp got.1)
  have eq : z.1 = threshold D (p x) := le_antisymm got.2
    (Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right (best.2 _ hy) (sq_nonneg _)).trans low))
  change locate ask cap = _
  rw [locate,above,Option.map_some]
  exact congrArg some eq

variable [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (h : Valid R p) (bounds : Bounded R p D B)
include h bounds

theorem small_minimum (s) (hit : ∃ x, Meets R s x) :
    ∃ x, Best R p s x ∧ (p x).den ≤ D ∧ p x ≤ (B:ℚ) := by
  obtain ⟨t,x,_,best,ok,rig⟩ := h.attains_rigid hit
  exact ⟨x,best,bounds t rig x ok⟩

theorem identifies {ask : Queries I K} (test : Tests R p D ask) {x : Point K}
    (best : Best R p ∅ x) (den : (p x).den ≤ D) (s) :
    ask s (threshold D (p x)) = true ↔ HasCost R p (p x) s := by
  rw [test]
  refine face_test (Meets R s) p den (h.lower x best.1.1)
    (fun z hz => best.2 z (down (empty_subset _) hz)) ?_
  intro hit
  obtain ⟨q,best,small,_⟩ := small_minimum h bounds s hit
  exact ⟨q,best.1,small,best.2⟩

end Polylog.Exact.Faces

namespace Polylog.Exact.Faces
open Finset
variable {I K : Type} [DecidableEq I] [DecidableEq K]

def select (order : List (I ⊕ K)) (ask : Queries I K) (cap : ℕ) :=
  (locate ask cap).map fun j => grow (fun s => ask s j) order ∅

def viaTests (order : List (I ⊕ K)) (ask : Queries I K) (cap : ℕ)
    (recover : Finset (I ⊕ K) → Point K) :=
  (select order ask cap).map recover

def Correct (R : I → Row K) (p : Row K) : Option (Point K) → Prop
  | none => ∀ x, ¬ Meets R ∅ x
  | some x => Best R p ∅ x

variable [Fintype I] [Fintype K] {R : I → Row K} {p : Row K} {D B : ℕ}
    (h : Valid R p) (bounds : Bounded R p D B)
    {order : List (I ⊕ K)} (all : ∀ i, i ∈ order) {ask : Queries I K} (test : Tests R p D ask)
include h bounds all test

theorem select_spec (hit : ∃ x, Meets R ∅ x) :
    ∃ s x, select order ask (B*D^2) = some s ∧ Rigid R s ∧ Meets R s x ∧ Best R p ∅ x := by
  obtain ⟨x,best,den,le⟩ := small_minimum h bounds ∅ hit
  let decideAt := fun s => ask s (threshold D (p x))
  let s := grow decideAt order ∅
  have spec : ∀ t, decideAt t = true ↔ HasCost R p (p x) t :=
    identifies h bounds test best den
  obtain ⟨_,ok,top⟩ := grow_spec decideAt _ spec (fun _ _ sub => has_down sub)
    order ∅ ⟨x,best.1,rfl⟩
  have rig : Rigid R s := rigid_of_maximal h.rows h.price ok
    (fun y hy => best.2 y (down (empty_subset _) hy)) (fun i => top i (all i))
  obtain ⟨y,hy,e⟩ := ok
  refine ⟨s,y,?_,rig,hy,down (empty_subset _) hy,fun z hz => e.trans_le (best.2 z hz)⟩
  rw [select,locate_exact test best le]
  rfl

theorem viaTests_spec (recover : Finset (I ⊕ K) → Point K)
    (exactAt : ∀ s, Rigid R s → ∀ x, Meets R s x → recover s = x) :
    Correct R p (viaTests order ask (B*D^2) recover) := by
  by_cases hit : ∃ x, Meets R ∅ x
  · obtain ⟨s,x,eq,rig,ok,best⟩ := select_spec h bounds all test hit
    rw [viaTests,eq,Option.map_some,exactAt s rig x ok]
    exact best
  · have no : ask ∅ (B*D^2) ≠ true := by
      intro yes
      obtain ⟨x,ok,_⟩ := (test _ _).mp yes
      exact hit ⟨x,ok⟩
    have out : viaTests order ask (B*D^2) recover = none := by
      simp [viaTests,select,locate,probe,no]
    rw [out]
    exact fun x ok => hit ⟨x,ok⟩

end Polylog.Exact.Faces
