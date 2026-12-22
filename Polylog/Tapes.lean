import Polylog.Recent
import Polylog.Tuned

/-! A record uses one feed inherited from its supplier. All old levels
read suffixes of that same feed. -/
namespace Polylog.Fund.Tape
open Motion Shared Work Finset
variable {V : Type} (t : Tape V) (b : ℕ) (z : ℚ) (L : ℕ)

def start := recent (tag t.clock t.Y b z L) t.N

def cut (a : ℕ) : Tape V where
  Y i := t.Y (a+i)
  f i := t.f (a+i)
  N := t.N-a
  clock i := t.clock (a+i)
  error := t.error

def epoch := t.cut (t.start b z L)
theorem start_le : t.start b z L ≤ t.N := (recent_spec _ _).1

theorem endTime : t.start b z L + (t.epoch b z L).N = t.N :=
  Nat.add_sub_of_le (t.start_le b z L)

theorem epoch_last : (t.epoch b z L).Y (t.epoch b z L).N = t.Y t.N :=
  congrArg t.Y (t.endTime b z L)

theorem epoch_value : (t.epoch b z L).f (t.epoch b z L).N = t.f t.N :=
  congrArg t.f (t.endTime b z L)

theorem epoch_same :
    let a := t.epoch b z L
    tag a.clock a.Y b z L 0 = tag a.clock a.Y b z L a.N := by
  change tag t.clock t.Y b z L (t.start b z L + 0) =
    tag t.clock t.Y b z L (t.start b z L + (t.epoch b z L).N)
  rw [t.endTime]
  exact (recent_spec _ _).2

variable {t} {G : Graph V} {B : ℚ}

theorem epoch_feed (h : Feed G B t.Y t.f t.N t.clock t.error) :
    let a := t.epoch b z L
    Feed G B a.Y a.f a.N a.clock a.error := by
  let a := t.start b z L
  have mono : Monotone (fun i => a+i) := fun _ _ e => Nat.add_le_add_left e _
  have bound : a + (t.epoch b z L).N ≤ t.N := (t.endTime b z L).le
  exact h.old (Z := fun i => t.Y (a+i)) mono bound
    (fun _ _ le hi => h.grows _ _ (mono le) ((mono hi).trans bound))
    (fun _ _ => Subset.refl _)

def restrict (Y : ℕ → Finset V) (t : Tape V) (u : ℕ → ℕ) (n : ℕ) : Tape V :=
  ⟨Y,t.f ∘ u,n,t.clock ∘ u,t.error⟩

theorem inherit_feed (h : Feed G B t.Y t.f t.N t.clock t.error)
    {Y : ℕ → Finset V} {n : ℕ} {u : ℕ → ℕ} (mono : Monotone u) (last : u n ≤ t.N)
    (grow : ∀ i j, i ≤ j → j ≤ n → Y i ⊆ Y j) (sub : ∀ i ≤ n, Y i ⊆ t.Y (u i)) :
    let a := restrict Y t u n
    Feed G B a.Y a.f a.N a.clock a.error :=
  h.old mono last grow sub

end Polylog.Fund.Tape
