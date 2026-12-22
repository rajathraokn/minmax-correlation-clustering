import Polylog.Barrier

/-! The journal comparison follows from persistent exclusions. It no
longer needs to be assumed as an independent condition on an update. -/
namespace Polylog.Fund.Sheet
open Shared Work Motion Finset
variable {V : Type} (D : Sheet V) (A : Scale) (r : Request V) (P : Plan V)

def past (j i : ℕ) : Reading :=
  ⟨D.tape.clock 0,D.tape.clock i,(D.tape.Y i).card,widthAt r j⟩

def banned (j : ℕ) (W : Finset V) (Q : Net V) (key : Key Route) :=
  ∃ i ≤ D.tape.N, key = Journal.report A D.route j (D.past r j i) ∧
    D.tape.blocks ((D.frame A).b A j) (widthAt r j) i P.G P.B W Q

def protectedAt (j : ℕ) (S : Journal) (W : Finset V) (Q : Net V) :=
  ∀ x ∈ S.failures, x.1 = D.route → x.2.1 = j → D.banned A r P j W Q x

variable {D A r P} {j : ℕ} {S : Journal} {W R : Finset V} {Q T : Net V}

theorem banned.keep {E : Sheet V} {s : Request V} {x : Key Route}
    (h : D.banned A r P j W Q x) (eq : E.route = D.route) (rad : s.τ = r.τ)
    (e : D.tape.Continues E.tape) (step : Net.Step P.G P.B W Q R T) :
    E.banned A s P j R T x := by
  obtain ⟨i,hi,key,block⟩ := h
  refine ⟨i,hi.trans e.length,?_,?_⟩
  · rw [key,past,past,eq,e.clocks 0 (Nat.zero_le _),e.clocks i hi,e.sets i hi]
    simp only [widthAt,rad]
  · unfold frame widthAt
    rw [eq,rad]
    exact block.keep hi e step

variable [LinearOrder V] (h : D.Ready A r P)
include h

theorem Ready.seen_at (a : D.active A r j) {i : ℕ} (le : i ≤ D.tape.N) :
    (D.frame A).Seen A j (D.past r j i) := by
  have bound := h.seen a
  have cap := card_le_card (h.feed.grows i _ le le_rfl)
  have last := h.feed.trace.mono i _ le le_rfl
  exact Frame.old_reading h.align.params (h.radius_bound a)
    (h.feed.trace.nonneg 0 (Nat.zero_le _)) (h.feed.trace.mono 0 i (Nat.zero_le _) le)
    ((sub_le_sub last (le_refl (D.tape.clock 0))).trans h.span) (cap.trans bound.size)

theorem Ready.advanced (a : D.active A r j) (ok : D.protectedAt A r P j S W Q)
    (point : Q.model P.G P.B W 1 r.d) :
    Journal.Advanced A S D.route j (D.reading r j) := by
  intro x mem loc lvl
  obtain ⟨i,hi,key,block⟩ := ok x mem loc lvl
  refine ⟨D.past r j i,h.seen_at a hi,key,rfl,rfl,?_⟩
  have no := block r.d point
  rw [← h.point] at no
  have hb : 0 < (D.frame A).b A j := (Quota.parameters _).1
  have pos : 0 < widthAt r j := (h.scene j a).pos
  exact Tape.depart (L := A.L) h.feed hi h.align.params.params.hl hb pos
    (h.align.params.params.accurate h.precision hb (h.radius_bound a)) no

theorem Ready.permit (a : D.active A r j) (ok : D.protectedAt A r P j S W Q)
    (point : Q.model P.G P.B W 1 r.d) :
    (D.notice r j).Valid A S :=
  h.valid_notice a (h.advanced a ok point)

end Polylog.Fund.Sheet
