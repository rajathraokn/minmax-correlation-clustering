import Polylog.Tapes
import Polylog.Provider

/-! A sheet is one node in the cache. Its entire old schedule, including
the start time of every level, is computed from a single supplier tape. -/
namespace Polylog.Fund
open Anchor Shared Motion Work Finset

structure Sheet (V : Type) where
  route : Route
  tape : Tape V
  nets : ℕ → ℕ → V × V → Net V

namespace Sheet
variable {V : Type} (D : Sheet V) (A : Scale) (r : Request V) (P : Plan V)

def frame := Route.frame A D.route
def widthAt (j : ℕ) := Schedule.rho r.τ j

def view (j : ℕ) :=
  D.tape.epoch ((D.frame A).b A j) (widthAt r j) A.L

def schedule : Schedule V := ⟨A,D.frame A,D.view A r⟩

def raw (j : ℕ) : Samples V :=
  let t := D.view A r j
  let a := D.tape.N - t.N
  ⟨t.N,A.meshSize,t.Y,fun i => D.nets j (a+i)⟩

def reading (j : ℕ) : Reading :=
  ⟨D.tape.clock 0,D.tape.clock D.tape.N,(D.tape.Y D.tape.N).card,widthAt r j⟩

def notice (j : ℕ) : Notice := ⟨D.route,j,D.reading r j⟩

variable [LinearOrder V]

def active (j : ℕ) := ((D.schedule A r).series r).active j
instance (j : ℕ) : Decidable (D.active A r j) := by unfold active; infer_instance

structure Ready : Prop where
  path : Route.Legal A D.route
  align : (D.schedule A r).Aligned r P
  feed : Feed P.G P.B D.tape.Y D.tape.f D.tape.N D.tape.clock D.tape.error
  last : D.tape.Y D.tape.N = r.Y
  point : (fun u v => D.tape.f D.tape.N (u,v)) = r.d
  precision : A.Precise D.tape.error
  span : D.tape.clock D.tape.N - D.tape.clock 0 ≤ 2*((D.frame A).M A:ℚ)^2

variable {D A r P} (h : D.Ready A r P)
include h

theorem Ready.radius_bound {j : ℕ} (a : D.active A r j) : 1 ≤ widthAt r j * A.Z := by
  have pos : 0 < widthAt r j := by
    have := h.align.rad
    unfold widthAt Schedule.rho Plan.C
    positivity
  exact radius_range (A := A) h.align.levels.symm h.align.depth.symm h.align.scaled
    a.1 pos.le ((D.schedule A r).radius r j)

theorem Ready.current (j : ℕ) (a : D.active A r j) :
    (D.schedule A r).Current r P j := by
  have lev : A.L = P.L := h.align.levels
  let b := (D.frame A).b A j
  let z := widthAt r j
  refine ⟨Tape.epoch_feed b z A.L h.feed,
    (D.tape.epoch_last b z A.L).trans h.last,?_,?_,?_⟩
  · exact (congrArg (fun f : V × V → ℚ => fun u v => f (u,v))
      (D.tape.epoch_value b z A.L)).trans h.point
  · rw [← lev]
    exact h.align.params.params.accurate h.precision (Quota.parameters _).1 (h.radius_bound a)
  · rw [← lev]
    exact D.tape.epoch_same b z A.L

theorem Ready.seen {j : ℕ} (a : D.active A r j) :
    (D.frame A).Seen A j (D.reading r j) := by
  have size := h.align.size
  rw [← h.last,← h.align.capacity] at size
  exact Frame.old_reading h.align.params (h.radius_bound a)
    (h.feed.trace.nonneg 0 (Nat.zero_le _)) (h.feed.trace.mono 0 _ (Nat.zero_le _) le_rfl)
    h.span size

theorem Ready.valid_notice {j : ℕ} {S : Journal} (a : D.active A r j)
    (up : Journal.Advanced A S D.route j (D.reading r j)) :
    (D.notice r j).Valid A S :=
  ⟨h.path,a.1.trans_eq h.align.rem.symm,a.2,h.seen a,up⟩

theorem Ready.scene (j : ℕ) (a : D.active A r j) :
    ((D.schedule A r).scene r j).Valid P.G P.B :=
  (h.align.observed (h.current j a)).1

end Sheet
end Polylog.Fund
