import Polylog.WindowChild
import Polylog.Reload

/-! Successful page preparation and history reconstruction agree on
the actual old and window requests used by the depth-first walk. -/
namespace Polylog.Fund.Sheet
open Shared Work Anchor Finset
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale} {P : Plan V}
    {r : Request V} (h : D.Ready A r P) {M : Page V}
    (ok : (source h).prepare = .ok M) {j : ℕ} (a : D.active A r j)
include ok

attribute [local irreducible] Shared.LP.Model.run

theorem prepared :
    ∃ tables, M = (D.schedule A r).page r tables ∧
      ∀ i, ∀ b : D.active A r i, success h b ∧ tables i = full h b := by
  let C := D.schedule A r
  let W := source h
  change C.load r (W.base 0) W.level = .ok M at ok
  unfold Schedule.load at ok
  cases e : scan (W.base 0) (Schedule.fetch W.level) (C.levels r) with
  | error t => simp [e] at ok
  | ok f =>
    simp only [e,Except.ok.injEq] at ok
    refine ⟨f,ok.symm,?_⟩
    intro i b
    have hit := scan_success e i ((C.mem_levels r _).mpr b)
    unfold Schedule.fetch at hit
    have good : W.level i = some (f i) := by
      cases eq : W.level i with
      | none => simp [eq] at hit
      | some T =>
        simp only [eq,Except.ok.injEq] at hit
        exact congrArg some hit
    rw [Schedule.Source.level,dite_eq_left (show (C.series r).active i from b),
      Samples.build] at good
    split at good
    next yes => exact ⟨yes,(Option.some.inj good).symm⟩
    next => cases good

include a
theorem old_request :
    success h a ∧ M.request P (.old j) = oldNeed h a := by
  obtain ⟨f,rfl,tables⟩ := prepared h ok
  refine ⟨(tables j a).1,?_⟩
  let F := (D.schedule A r).scene r j
  exact congrArg (fun T : Table V =>
    (⟨T.K,r.m-(j+1),T.exceptions F ∩ r.Y,r.d,F.radius/65536⟩ : Request V)) (tables j a).2

theorem window_request (x : Window h j) :
    success h a ∧ M.request P (.window j x.center x.opponent.val x.index) = x.need a := by
  obtain ⟨f,rfl,tables⟩ := prepared h ok
  refine ⟨(tables j a).1,?_⟩
  let F := (D.schedule A r).scene r j
  let M' := (D.schedule A r).page r f
  refine (M'.request_window P j x.center x.coord).trans ?_
  exact congrArg (fun T : Table V =>
    let B := T.bank F x.center
    (⟨B.s/B.H,P.J,B.domain (T.exceptions F) x.coord,T.metric T.N (x.pair a).val,
      B.width/4⟩ : Request V)) (tables j a).2

end Polylog.Fund.Sheet

namespace Polylog.Fund
open Shared Work Sheet Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {A : Scale} {P : Plan V}
    {r : Request V} {L : EventLog V}

namespace Visit
variable (u : Visit A P r) {j : ℕ} (a : u.data.active A r j)
    (nets : ℕ → ℕ → V × V → Net V)
    (paths : Paths u.ready) (yes : success u.ready a) (ns : ¬ (oldNeed u.ready a).small)

theorem old_located (p : u.Located L) : (u.oldChild a nets paths yes ns).Located L := by
  have eq : (u.oldChild a nets paths yes ns).owner = u.owner := Route.owner_old A _ _ _ _
  refine ⟨?_,fun e => p.domain (eq.symm.trans e)⟩
  rw [eq]
  exact p.latest

theorem old_loaded (p : Loaded u.ready L) :
    Loaded ((u.oldChild a nets paths yes ns).reload L).ready L :=
  reload_loaded (u.oldChild a nets paths yes ns).ready L ((finish_le u.ready a).trans p.1)

end Visit

namespace Sheet.Window
variable {D : Sheet V} {h : D.Ready A r P} {j : ℕ} (a : D.active A r j)
    (x : Window h j) (paths : Paths h) (yes : success h a) (ns : ¬ (x.need a).small)
    (nets : ℕ → ℕ → V × V → Net V)

theorem located (cache : Loaded h L) :
    (x.childVisit a paths yes ns nets).Located L := by
  have eq : (x.childVisit a paths yes ns nets).owner = queryKey h j (x.pair a) :=
    query_owner h a (x.pair a) x.slot_lt
  constructor
  · rw [eq]
    exact forest_end h L a cache (x.pair a)
  · intro no
    rw [eq] at no
    unfold queryKey at no
    cases no

theorem loaded (cache : Loaded h L) :
    Loaded ((x.childVisit a paths yes ns nets).reload L).ready L :=
  reload_loaded (x.childVisit a paths yes ns nets).ready L ((finish_le h a).trans cache.1)

end Sheet.Window
end Polylog.Fund
