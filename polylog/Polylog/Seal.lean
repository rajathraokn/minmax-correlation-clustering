import Polylog.Barred
import Polylog.Levels

/-! A failed read yields a specific supplier update. The new journal
obligation is a consequence of that update, including when the supplier
is larger than the request. -/
namespace Polylog.Fund.Sheet
open Shared Shared.LP Work Motion Anchor Finset
variable {V : Type} [LinearOrder V] {D : Sheet V} {A : Scale} {r : Request V} {P : Plan V}
    (h : D.Ready A r P) {j : ℕ} (a : D.active A r j) (Q : Net V)

def splice :=
  let U := D.raw A r j
  let T := base h j
  let F := (D.schedule A r).scene r j
  T.repair (h.scene j a) (U.Y U.N) (U.nets T F U.N) Q

def report (D : Sheet V) (A : Scale) (r : Request V) (j : ℕ) :=
  Journal.report A D.route j (D.reading r j)

def birth (D : Sheet V) (A : Scale) (r : Request V) (j : ℕ) :=
  D.tape.start ((D.frame A).b A j) (widthAt r j) A.L

omit [LinearOrder V] in
theorem report_birth :
    D.report A r j = Journal.report A D.route j (D.past r j (D.birth A r j)) := by
  let b := (D.frame A).b A j
  let z := widthAt r j
  have eq := (recent_spec (tag D.tape.clock D.tape.Y b z A.L) D.tape.N).2
  change stamp (allowance b z A.L) b (D.tape.clock (D.birth A r j))
    (D.tape.Y (D.birth A r j)).card =
    stamp (allowance b z A.L) b (D.tape.clock D.tape.N) (D.tape.Y D.tape.N).card at eq
  unfold report Journal.report Frame.index
  change (D.route,j,stamp (allowance b z A.L) b (D.tape.clock D.tape.N) (D.tape.Y D.tape.N).card -
    stamp (allowance b z A.L) b (D.tape.clock 0) 0) = _
  rw [← eq]
  rfl

variable {W : Finset V}
include h a

theorem Ready.splice_step (paths : Paths h) (grow : r.Y ⊆ W) :
    Net.Step P.G P.B W Q W (splice h a Q) := by
  let U := D.raw A r j
  have fam := h.family paths j a
  have endEq : U.Y U.N = r.Y := (h.current j a).last
  have sub : U.Y U.N ⊆ W := by rw [endEq]; exact grow
  exact (base h j).repair_step (h.scene j a) _ _ Q
    (fam.inclusion (Nat.zero_le _) le_rfl) sub
    (fun i => (fam.path i).legal le_rfl)

variable [Fintype V]
attribute [local irreducible] Model.run Decision

theorem Ready.barrier (paths : Paths h) (grow : r.Y ⊆ W)
    (legal : Net.Legal P.G P.B W Q)
    (bad : (D.raw A r j).answer (base h j) (h.scene j a) = none) :
    D.banned A r P j W (splice h a Q) (D.report A r j) := by
  refine ⟨D.birth A r j,D.tape.start_le _ _ _,report_birth,?_⟩
  intro x hx
  let T := base h j
  let F := (D.schedule A r).scene r j
  let U := D.raw A r j
  let X := U.nets T F U.N
  have fam := h.family paths j a
  have endEq : U.Y U.N = r.Y := (h.current j a).last
  have sub : U.Y U.N ⊆ W := by rw [endEq]; exact grow
  have built (i) : Net.Legal P.G P.B (U.Y U.N) (X i) := (fam.path i).legal le_rfl
  change (T.repair (h.scene j a) (U.Y U.N) X Q).model P.G P.B W 1 x at hx
  rw [Table.repair,Net.splice_model] at hx
  exact T.must_leave (h.scene j a) (fun i => (X i).model P.G P.B (U.Y U.N))
    (fun i => (X i).size) (fam.inclusion (Nat.zero_le _) le_rfl) sub legal built
    (fun goal => ((T.attempted (h.scene j a) (U.Y U.N) X U.grid built).failed bad)
      (((T.form (h.scene j a)).feasible_iff _ _).mpr goal)) hx

theorem Ready.commit (paths : Paths h) (grow : r.Y ⊆ W)
    (legal : Net.Legal P.G P.B W Q) (point : Q.model P.G P.B W 1 r.d)
    {S : Journal} (prev : D.protectedAt A r P j S W Q)
    (bad : (D.raw A r j).answer (base h j) (h.scene j a) = none) :
    (D.notice r j).Valid A S ∧ Net.Step P.G P.B W Q W (splice h a Q) ∧
    D.protectedAt A r P j ((D.notice r j).write A S) W (splice h a Q) := by
  have step := h.splice_step a Q paths grow
  refine ⟨h.permit a prev point,step,?_⟩
  intro x mem loc lvl
  have eq (u : Route) : (S.register u).failures = S.failures := by
    induction u with
    | nil => rfl
    | cons _ _ ih => exact ih
  change x ∈ insert (D.report A r j) (S.register D.route).failures at mem
  rw [eq] at mem
  rcases mem_insert.mp mem with new | old
  · rw [new]
    exact h.barrier a Q paths grow legal bad
  · exact (prev x old loc lvl).keep rfl rfl
      ⟨le_rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩ step

end Polylog.Fund.Sheet
