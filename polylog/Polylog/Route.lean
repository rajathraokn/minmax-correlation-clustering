import Polylog.Indexing

/-! A recursive record is addressed by a reversed list of four
integer fields per descent. Capacity, reference and depth are
computed from the address, even for discarded records. -/
namespace Polylog.Work
open Finset
abbrev Route := List Digit
namespace Route
variable (A : Scale)

def step (F : Frame) (u : Digit) : Frame :=
  if u.branch = 0 then F.old A u.level else F.window A u.level

def frame : Route → Frame
  | [] => Frame.first A
  | u :: a => step A (frame a) u

def head : Route → Digit
  | [] => ⟨0,0,0,0⟩
  | x :: _ => x

def store (S : Finset Route) : Cache Route where
  seen := S
  root := []
  parent := List.tail
  level a := (head a).level
  D a := (frame A a).D A
  ratio a j := (frame A a).Q A j

structure Admissible (F : Frame) (u : Digit) : Prop where
  level : u.level ≤ F.m
  live : 0 < F.s A u.level
  outer : u.outer < (F.X A u.level)^8
  inner : u.inner < (F.X A u.level)^8
  branch : u.branch < 1+A.P*(F.X A u.level)^2
  old : u.branch = 0 → 0 < F.s A (u.level+1)
  new : u.branch ≠ 0 → A.H ≤ F.s A u.level

variable {A} {F : Frame} {u : Digit} {a : Route}

theorem old {j : ℕ} {r s : Reading} (p : F.Valid A)
    (le : j ≤ F.m) (pos : 0 < F.s A (j+1)) (h : F.Seen A j r) (g : F.Seen A j s) :
    Admissible A F (Digit.old j (F.index A j r) (F.index A j s)) := by
  have hp := p.params.two
  exact ⟨le,lt_of_lt_of_le (Nat.mul_pos (by omega) pos) (p.quota j),
    Frame.index_lt p h,Frame.index_lt p g,by simp [Digit.old],fun _ => pos,
    fun bad => (bad rfl).elim⟩

theorem window {j q w : ℕ} {r s : Reading} (p : F.Valid A) (le : j ≤ F.m)
    (big : A.H ≤ F.s A j) (h : F.Seen A j r) (g : F.Seen A j s)
    (pair : q < (F.X A j)^2) (slot : w < A.P) :
    Admissible A F (Digit.window j (F.index A j r) (F.index A j s) A.P q w) := by
  have hp := p.params.two
  exact ⟨le,lt_of_lt_of_le (by omega) big,Frame.index_lt p h,Frame.index_lt p g,
    Digit.window_lt pair slot,fun bad => by simp [Digit.window] at bad,fun _ => big⟩

theorem Admissible.next (h : Admissible A F u) (p : F.Valid A) :
    (step A F u).Valid A ∧ (step A F u).D A * F.Q A u.level ≤ F.D A := by
  unfold step
  split
  next b =>
    obtain ⟨_,ok,eq⟩ := p.next h.level (h.old b)
    refine ⟨ok,?_⟩
    rw [Frame.D,eq]
    exact (p.decrease (z := 0) h.live (by simp)).1
  next b =>
    obtain ⟨ok,eq,mul⟩ := p.fresh (h.new b)
    refine ⟨ok,?_⟩
    rw [Frame.D,eq]
    exact (p.decrease h.live mul.le).2

structure Closed (A : Scale) (S : Finset Route) : Prop where
  scale : A.Valid
  root : [] ∈ S
  step : ∀ u a, u :: a ∈ S → a ∈ S ∧ Admissible A (frame A a) u

variable {S : Finset Route} (h : Closed A S)
include h

theorem Closed.valid (mem : a ∈ S) : (frame A a).Valid A := by
  induction a with
  | nil => exact Frame.first_valid h.scale
  | cons u a ih =>
    obtain ⟨m,e⟩ := h.step _ _ mem
    exact (e.next (ih m)).1

theorem Closed.fiber {r : Route} {j : ℕ} (mem : r ∈ (store A S).group a j) :
    r = head r :: a ∧ (head r).level = j ∧ Admissible A (frame A a) (head r) := by
  obtain ⟨mc,lev⟩ := mem_filter.mp mem
  obtain ⟨ns,par⟩ := mem_filter.mp mc
  obtain ⟨ne,mr⟩ := mem_erase.mp ns
  cases r with
  | nil => exact (ne rfl).elim
  | cons u l =>
    change l = a at par
    subst l
    exact ⟨rfl,lev,(h.step u a mr).2⟩

theorem Closed.count (mem : a ∈ S) (j : ℕ) :
    ((store A S).group a j).card ≤ ((frame A a).Q A j)^A.cost := by
  let F := frame A a
  let X := F.X A j
  let T := range (X^8) ×ˢ (range (X^8) ×ˢ range (1+A.P*X^2))
  have small : T.card ≤ (F.Q A j)^A.cost := by
    simp only [T,card_product,card_range,← mul_assoc]
    have big := (h.valid mem).major j
    exact level_count (N := X) rfl big.1 le_rfl le_rfl le_rfl big.2.2
  apply le_trans _ small
  apply card_le_card_of_injOn (fun r : Route => (head r).key)
  · intro r hr
    obtain ⟨_,lev,e⟩ := h.fiber hr
    subst j
    exact mem_product.mpr ⟨mem_range.mpr e.outer,mem_product.mpr
      ⟨mem_range.mpr e.inner,mem_range.mpr e.branch⟩⟩
  · intro r hr t ht same
    obtain ⟨er,lr,_⟩ := h.fiber hr
    obtain ⟨et,lt,_⟩ := h.fiber ht
    exact er.trans ((congrArg (fun u => u :: a) (Digit.unique (lr.trans lt.symm) same)).trans et.symm)

theorem Closed.cache : (store A S).Valid A.H A.cost := by
  refine ⟨h.scale.two,h.root,?_,?_,?_,?_,?_,?_⟩
  · intro a _
    change 0 < (frame A a).D A
    unfold Frame.D Frame.M Frame.k
    positivity
  · intro r hr
    obtain ⟨ne,m⟩ := mem_erase.mp hr
    cases r with
    | nil => exact (ne rfl).elim
    | cons u l => exact (h.step u l m).1
  · intro a ha r hr
    have e := h.fiber (a := a) (j := (head r).level) (r := r)
      (mem_filter.mpr ⟨hr,rfl⟩)
    exact lt_of_le_of_lt (e.2.2.level.trans (h.valid ha).depth) h.scale.levels
  · intro a ha j _
    exact (h.valid ha).q j
  · intro a ha j _
    exact h.count ha j
  · intro a ha j _ r hr
    obtain ⟨eq,lev,ad⟩ := h.fiber hr
    change (frame A r).D A * (frame A a).Q A j ≤ (frame A a).D A
    nth_rw 1 [eq]
    rw [← lev]
    exact (ad.next (h.valid ha)).2

end Route
end Polylog.Work
