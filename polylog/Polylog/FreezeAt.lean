import Polylog.Phase

/-! Forget samples after a given time. The old and joint flags read
only the finite prefix, and the padding reads only the initial row. -/
namespace Polylog.Motion
open Finset
variable {V A : Type} {T : Finset V} {B : Finset A} {N b : ℕ} {z : ℚ}
    {f g : ℕ → V × A → ℚ}

theorem marked_same (eq : ∀ i ≤ N, f i = g i) :
    marked T B f N b z = marked T B g N b z := by
  apply Finset.filter_congr
  intro v _
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  rw [eq t (Nat.le_of_lt_succ (mem_range.mp ht)),eq 0 (Nat.zero_le _)]

end Polylog.Motion
namespace Polylog.Anchor.Table
open Shared Motion
variable {V : Type} [DecidableEq V] (T : Table V) (F : Scene V)

def truncate (t : ℕ) : Table V :=
  { T with N := t, t := T.t₀, path := fun i => T.path (min i t) }

theorem trunc_flags (n : ℕ) :
    (T.truncate n).exceptions F = ({ T with N := n } : Table V).exceptions F := by
  have eq : (T.truncate n).shifted F = ({ T with N := n } : Table V).shifted F := by
    refine marked_same ?_
    intro i hi
    exact congrArg T.path (min_eq_left hi)
  unfold exceptions
  rw [eq]
  rfl

def padAt (p : V × V) (w : ℕ) : Finset V :=
  let l := opponents F p.1
  if h : l.idxOf p.2 < l.length then
    (T.bank F p.1).pad (⟨l.idxOf p.2,h⟩,w)
  else ∅

theorem pad_pair (c : V) (x : Index F c × ℕ) :
    T.padAt F (pair F c x.1) x.2 = (T.bank F c).pad x := by
  have dup : (opponents F c).Nodup := List.nodup_dedup _
  unfold padAt pair
  dsimp only
  simp only [List.get_idxOf dup,dite_eq_left x.1.isLt]

theorem trunc_pad (n : ℕ) (c : V) (x : Index F c × ℕ) :
    (T.truncate n).padAt F (pair F c x.1) x.2 =
      (({ T with N := n } : Table V).bank F c).pad x := by
  rw [pad_pair]
  have eq : (T.truncate n).metric 0 = ({ T with N := n } : Table V).metric 0 := by
    funext p u v
    simp [truncate,metric]
  unfold bank
  rw [eq]
  rfl

end Polylog.Anchor.Table
