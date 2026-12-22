import Polylog.Registry

/-! No second size test is necessary when enumerating windows of a
valid table. A concrete observed scene also keeps both child domains
inside the current supplier domain. -/
namespace Polylog.Anchor.Table
open Shared Finset
variable {V : Type} [DecidableEq V] (T : Table V) (F : Scene V)

theorem inside (sub : F.Y₀ ⊆ F.Y) (exc : F.exc ⊆ F.Y) :
    T.exceptions F ⊆ F.Y := by
  intro u hu
  rcases mem_union.mp hu with left|right
  · rcases mem_union.mp left with old|cost
    · exact exc old
    · exact sub (mem_filter.mp cost).1
  · exact sub (mem_filter.mp right).1

theorem window_inside (sub : F.Y₀ ⊆ F.Y) (exc : F.exc ⊆ F.Y)
    (c : V) (i : Index F c × ℕ) :
    (T.bank F c).domain (T.exceptions F) i ⊆ F.Y := by
  intro u hu
  rcases mem_union.mp hu with pad|extra
  · have m : u ∈ (T.bank F c).pts := (mem_filter.mp pad).1
    change u ∈ (if (F.localSet c).card ≤ T.s then F.localSet c else ∅) at m
    split at m
    · exact sub (mem_filter.mp m).1
    · exact (notMem_empty _ m).elim
  · exact T.inside F sub exc extra

end Polylog.Anchor.Table

namespace Polylog.Fund
open Anchor Shared Motion Finset
variable {V : Type}

namespace Schedule
variable [LinearOrder V] {D : Schedule V} {P : Plan V} {r : Request V} {j : ℕ}

theorem Current.inside (h : D.Current r P j) :
    (D.scene r j).exc ⊆ (D.scene r j).Y := by
  have grow := h.feed.grows 0 (D.old j).N (Nat.zero_le _) le_rfl
  intro u hu
  rcases mem_union.mp hu with arriving|marked
  · exact (mem_sdiff.mp arriving).1
  · exact grow (mem_filter.mp marked).1

end Schedule

namespace Page
variable [DecidableEq V] {D : Page V} {P : Plan V} {r : Request V}
    (h : D.Matches P r) {j : ℕ} (a : D.T.active j)
include h a

theorem Matches.fit (c : V) (i : Table.Index (D.T.F j) c × ℕ)
    (hi : i.2 < ((D.A j).bank (D.T.F j) c).count) : D.fits j c i :=
  ((D.A j).bank (D.T.F j) c).capacity hi _ (h.valid.table j a).capacity.2

theorem Matches.windows (c : V) :
    D.windows j c = ((List.finRange (opponents (D.T.F j) c).length).product
      (List.range ((D.A j).bank (D.T.F j) c).count)).map
      (fun i => Ticket.window j c i.1.val i.2) := by
  unfold Page.windows
  dsimp only
  congr 1
  apply List.filter_eq_self.mpr
  intro i hi
  exact decide_eq_true (h.fit a c i (List.mem_range.mp (List.mem_product.mp hi).2))

end Page
end Polylog.Fund

/-! Fix the baselines of the old and joint epochs. Their prefixes can
end at different times. Both child domains grow in the product order,
including after compacting a joint history. -/
namespace Polylog.Anchor
open Shared Motion Finset
variable {V : Type} [DecidableEq V]

structure IntervalData (V : Type) where
  Y : ℕ → Finset V
  f : ℕ → V × V → ℚ
  order : List V
  table : Table V
  z : ℚ

namespace IntervalData
variable (I : IntervalData V)

def frame (k : ℕ) :=
  observed (I.Y 0) (I.Y k) I.order I.f k I.table.K I.z

def atTime (t : ℕ) := { I.table with N := t }

def bad (k t : ℕ) := (I.atTime t).exceptions (I.frame k)
def old (k t : ℕ) := I.bad k t ∩ I.Y k

def window (k t : ℕ) (c : V) (x : Table.Index (I.frame 0) c × ℕ) :=
  ((I.atTime t).bank (I.frame k) c).domain (I.bad k t) x

def packed (k t : ℕ) := (I.atTime t).compact (I.frame k)

theorem compact_bad (k t : ℕ) : (I.packed k t).exceptions (I.frame k) = I.bad k t :=
  Table.same_exceptions _ _

theorem compact_window (k t : ℕ) (c : V) (x : Table.Index (I.frame 0) c × ℕ) :
    ((I.packed k t).bank (I.frame k) c).domain
      ((I.packed k t).exceptions (I.frame k)) x = I.window k t c x := by
  rw [I.compact_bad]
  rfl

variable {I} {k l t u : ℕ}

theorem bad_grow (grow : I.Y k ⊆ I.Y l) (ko : k ≤ l) (ti : t ≤ u) :
    I.bad k t ⊆ I.bad l u := by
  intro v hv
  rcases mem_union.mp hv with prior|moved
  · apply mem_union_left
    rcases mem_union.mp prior with exc|cost
    · apply mem_union_left
      rcases mem_union.mp exc with arrival|shift
      · obtain ⟨there,miss⟩ := mem_sdiff.mp arrival
        exact mem_union_left _ (mem_sdiff.mpr ⟨grow there,miss⟩)
      · exact mem_union_right _ (marked_grows ko shift)
    · exact mem_union_right _ cost
  · exact mem_union_right _ (marked_grows ti moved)

theorem old_grow (grow : I.Y k ⊆ I.Y l) (ko : k ≤ l) (ti : t ≤ u) :
    I.old k t ⊆ I.old l u := by
  intro v hv
  obtain ⟨b,y⟩ := mem_inter.mp hv
  exact mem_inter.mpr ⟨bad_grow grow ko ti b,grow y⟩

theorem window_grow (grow : I.Y k ⊆ I.Y l) (ko : k ≤ l) (ti : t ≤ u)
    (c : V) (x : Table.Index (I.frame 0) c × ℕ) :
    I.window k t c x ⊆ I.window l u c x := by
  intro v hv
  rcases mem_union.mp hv with pad|extra
  · exact mem_union_left _ pad
  · exact mem_union_right _ (bad_grow grow ko ti extra)

end IntervalData
end Polylog.Anchor
