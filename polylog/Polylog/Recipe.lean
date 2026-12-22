import Polylog.Schedule
import Polylog.Scan

/-! A finite scan over the active levels suffices to populate a page.
A failed level is reported by its actual index. -/
namespace Polylog.Fund.Schedule
open Anchor Shared Motion Work Finset
variable {V : Type} [LinearOrder V] (D : Schedule V) (r : Request V) (P : Plan V)

def levels := (List.range (r.m+1)).filter (fun j => decide ((D.series r).active j))

theorem mem_levels (j : ℕ) : j ∈ D.levels r ↔ (D.series r).active j := by
  rw [levels,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun a => ⟨Nat.lt_succ_of_le a.1,a⟩⟩

def page (tables : ℕ → Table V) : Page V := ⟨D.series r,r.τ,tables⟩

structure Entry (j : ℕ) (A : Table V) : Prop where
  valid : A.Valid (D.scene r j) P.G P.B
  s : A.s = D.s j
  K : A.K = D.s (j+1)
  H : A.H = D.scale.H
  slots : A.slots = D.scale.P

def fetch (solve : ℕ → Option (Table V)) (j : ℕ) : Except ℕ (Table V) :=
  match solve j with
  | none => .error j
  | some A => .ok A

def load (fallback : Table V) (solve : ℕ → Option (Table V)) : Except ℕ (Page V) :=
  match scan fallback (fetch solve) (D.levels r) with
  | .error j => .error j
  | .ok f => .ok (D.page r f)

variable {D r P} {fallback : Table V} {solve : ℕ → Option (Table V)}

theorem load_error {j : ℕ} (e : D.load r fallback solve = .error j) :
    (D.series r).active j ∧ solve j = none := by
  unfold load at e
  cases h : scan fallback (fetch solve) (D.levels r) with
  | ok f => simp [h] at e
  | error t =>
    simp only [h,Except.error.injEq] at e
    subst t
    obtain ⟨i,mem,hit⟩ := scan_failed h
    unfold fetch at hit
    cases a : solve i with
    | some x => simp [a] at hit
    | none =>
      simp only [a,Except.error.injEq] at hit
      subst j
      exact ⟨(D.mem_levels r _).mp mem,a⟩

variable (a : D.Aligned r P)
    (current : ∀ j, (D.series r).active j → D.Current r P j)
include a current

theorem Aligned.matches {tables : ℕ → Table V}
    (ok : ∀ j, (D.series r).active j → D.Entry r P j (tables j)) :
    (D.page r tables).Matches P r := by
  have two (j) (hj : (D.series r).active j) : 2 ≤ (tables j).H :=
    a.params.params.two.trans_eq (ok j hj).H.symm
  have bound (j) (hj : (D.series r).active j) : (tables j).s ≤ r.k :=
    (ok j hj).s.trans_le ((a.params.small j).trans_eq a.capacity)
  refine ⟨?_,rfl,rfl,rfl,rfl,bound,two⟩
  have depth := a.params.params.depth
  rw [a.depth,a.levels] at depth
  refine ⟨a.globalSize,depth,a.scaled,a.vertices,a.series_ok current,
    fun j hj => (ok j hj).valid,fun j hj => (ok j hj).K,
    fun j hj => (ok j hj).s,fun j _ => D.radius r j,?_,?_⟩
  · intro j hj
    change (tables j).slots = _
    rw [(ok j hj).slots,Scale.P,Scale.R,a.levels,a.depth,Plan.R]
  · intro j hj
    change (tables j).H ≤ _
    rw [(ok j hj).H,← a.levels]
    exact a.params.params.pad.2

theorem Aligned.loaded {M : Page V}
    (localEntry : ∀ j, (D.series r).active j → ∀ A, solve j = some A → D.Entry r P j A)
    (e : D.load r fallback solve = .ok M) : M.Matches P r := by
  unfold load at e
  cases h : scan fallback (fetch solve) (D.levels r) with
  | error t => simp [h] at e
  | ok f =>
    simp only [h,Except.ok.injEq] at e
    subst M
    apply a.matches current
    intro j live
    have eq := scan_success h _ ((D.mem_levels r _).mpr live)
    unfold fetch at eq
    cases hs : solve j with
    | none => simp [hs] at eq
    | some A =>
      simp only [hs,Except.ok.injEq] at eq
      exact localEntry _ live _ (hs.trans (congrArg some eq))

end Polylog.Fund.Schedule
