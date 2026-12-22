import Polylog.EventLog

/-! A failed read transfers a collection of deeper forests. Each owner
is transferred at most once. Arbitrary future writes to the same owner
are allowed. At depth d, count every forest at d and only the unspent
forests below it. The resulting bound controls even obsolete snapshots. -/
namespace Polylog.Work.Owner
open Finset

def depth : Owner → ℕ
  | none => 0
  | some (a,_,_,_) => a.length + 1

def belongs (t : Key Route) : Owner → Prop
  | none => False
  | some (a,j,e,_) => (a,j,e) = t

def live (F : Finset (Key Route)) : Owner → Prop
  | none => True
  | some (a,j,e,_) => (a,j,e) ∉ F

theorem before {F : Finset (Key Route)} {k : Owner} {t : Key Route}
    (h : live (insert t F) k) : live F k ∧ ¬belongs t k := by
  rcases k with _ | ⟨a,j,e,i⟩
  · exact ⟨trivial,id⟩
  · simp only [live,mem_insert,not_or,belongs] at *
    exact h.symm

theorem child_live {F : Finset (Key Route)} {k : Owner} {t : Key Route}
    (new : t ∉ F) (h : belongs t k) : live F k := by
  rcases k with _ | ⟨a,j,e,i⟩
  · exact False.elim h
  · change (a,j,e) = t at h
    subst t
    exact new

theorem owner_depth (A : Scale) (a : Route) :
    depth (Route.owner A a) ≤ a.length := by
  induction a with
  | nil => exact le_rfl
  | cons u a ih =>
    rw [Route.owner,List.length_cons]
    split
    · exact ih.trans (Nat.le_succ _)
    · exact le_rfl

end Polylog.Work.Owner

namespace Polylog.Fund.EventLog
open Work Shared Finset
variable {V : Type} {L : EventLog V} {F : Finset (Key Route)} {B : ℕ}

def Mass (L : EventLog V) (F : Finset (Key Route)) (B : ℕ) :=
  ∀ (d : ℕ) (S : Finset Owner), (∀ k ∈ S, d ≤ Owner.depth k) →
    (∀ k ∈ S, d < Owner.depth k → Owner.live F k) →
    ∑ k ∈ S, (L.latest k).size ≤ L.length * B

theorem empty_mass : Mass ([] : EventLog V) ∅ B := by
  intro d S _ _
  simp [latest,Net.size]

theorem Mass.one (h : L.Mass F B) (k : Owner) : (L.latest k).size ≤ L.length * B := by
  have b := h (Owner.depth k) {k} (by simp) (by simp)
  simpa using b

theorem sum_saved (T : Net V) (S : Finset Owner) {p : Owner} (mem : p ∈ S)
    {c : ℕ} (size : T.size = (L.latest p).size + c) :
    ∑ k ∈ S, ((L.save p T).latest k).size = (∑ k ∈ S, (L.latest k).size) + c := by
  rw [← sum_erase_add _ _ mem,← sum_erase_add S (fun k => (L.latest k).size) mem,
    stored,size,← add_assoc]
  congr 2
  exact sum_congr rfl fun k hk => congrArg Net.size
    (unchanged L p T (Ne.symm (mem_erase.mp hk).1))

theorem Mass.transfer (h : L.Mass F B) {t : Key Route} (fresh : t ∉ F)
    (p : Owner) (T : Net V) (U : Finset Owner)
    (down : ∀ k ∈ U, Owner.depth p < Owner.depth k)
    (take : ∀ k ∈ U, Owner.belongs t k) (count : U.card ≤ B)
    (size : T.size = (L.latest p).size + ((∑ k ∈ U, (L.latest k).size) + U.card)) :
    (L.save p T).Mass (insert t F) B := by
  intro d S depth free
  have prior (k) (m : k ∈ S) (lt : d < Owner.depth k) :=
    (Owner.before (free k m lt)).1
  have len : (L.save p T).length * B = L.length * B + B := by
    rw [save,List.length_cons,Nat.succ_mul]
  rw [len]
  by_cases mem : p ∈ S
  · have deeper (k) (m : k ∈ U) := lt_of_le_of_lt (depth p mem) (down k m)
    have dis : Disjoint S U := disjoint_left.mpr fun k ms mu =>
      (Owner.before (free k ms (deeper k mu))).2 (take k mu)
    have old := h d (S ∪ U)
      (fun k mk => (mem_union.mp mk).elim (depth k) (fun u => (deeper k u).le))
      (fun k mk => (mem_union.mp mk).elim (prior k)
        (fun u _ => Owner.child_live fresh (take k u)))
    rw [sum_union dis] at old
    rw [sum_saved T S mem size,← add_assoc]
    exact Nat.add_le_add old count
  · have eq : ∑ k ∈ S, ((L.save p T).latest k).size = ∑ k ∈ S, (L.latest k).size := by
      refine sum_congr rfl fun k mk => ?_
      rw [unchanged L p T (show p ≠ k from fun e => mem (e.symm ▸ mk))]
    rw [eq]
    exact (h d S depth prior).trans (Nat.le_add_right _ _)

end Polylog.Fund.EventLog
