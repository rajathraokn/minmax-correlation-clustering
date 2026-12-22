import Polylog.Evolution
import Polylog.Reference
import Polylog.Feed

/-! A single successful solve at the last observation implies success
at every earlier observation. The argument does not require the same
minimizer or the same active coordinates. -/
namespace Polylog.Shared.LP
open Finset Grid Motion
variable {I V : Type} {S : Finset I} {m : ℕ} {K : Set (I → ℚ)}
abbrev Answer (I : Type) := Option ((I → ℚ) × (I → ℚ))

def result (r : Answer I) := r.getD (fun _ => 0,fun _ => 0)

theorem Decision.live {r : Answer I} (d : Decision S m K r) :
    r.isSome = true ↔ K.Nonempty := by
  cases r with
  | none => exact iff_of_false (by simp) d
  | some p =>
    obtain ⟨x,q⟩ := p
    have h : Opt S m K (fun _ => 0) x q := d
    exact iff_of_true rfl ⟨x,h.mem⟩

theorem Decision.optimal {r : Answer I} (d : Decision S m K r) (live : K.Nonempty) :
    Opt S m K (fun _ => 0) (result r).1 (result r).2 := by
  cases r with
  | none => exact False.elim (d live)
  | some p => obtain ⟨x,q⟩ := p; exact d

theorem Decision.failed {r : Answer I} (d : Decision S m K r) (fail : r = none) :
    ¬ K.Nonempty := by
  subst r
  exact d

attribute [local irreducible] Model.run Decision

variable [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (B : ℚ) (T : ℕ → Net V) (m N : ℕ)

def rootAnswer (i : ℕ) := (mainModel G B (T i)).run m

def mainHistory : RootRun V where
  N := N
  m := m
  n i := (T i).size
  K i := (T i).model G B G.verts
  x i := (result (rootAnswer G B T m i)).1
  q i := (result (rootAnswer G B T m i)).2

theorem root_history (pos : 0 < m)
    (path : Net.Path G B N (fun _ => G.verts) T)
    (live : (rootAnswer G B T m N).isSome = true) :
    (mainHistory G B T m N).Valid G B := by
  refine ⟨pos,fun _ hi => path.legal hi,
    fun _ _ le endTime => (path.between le endTime).keep 1,?_⟩
  intro i hi
  obtain ⟨x,hx⟩ := (main_decision G B (T N) m).live.mp live
  exact (main_decision G B (T i) m).optimal
    ⟨x,(path.between hi le_rfl).keep 1 _ hx.1,hx.2⟩

end Polylog.Shared.LP
