import Polylog.VisitRun
import Polylog.FrontTrace

/-! A failed preparation returns its first failing level. Reading the presence bit of the saved table suffices, even if a different level also fails. -/

namespace Polylog.Exact.FirstBits
open Compile Shared.LP Work Fund Fund.Sheet Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node)
open WordList.Fold
open Fund.Packed (axes bufferWord capture)
open LevelBits (initial initial_eq initial_machine vectorWord)
open MarkBits (timeWord)
open Fund.Front (failure failure_scan)
attribute [local irreducible] Model.run jointAnswer Samples.offset
attribute [local instance] OldBits.planHard

section
theorem fetch_first {V : Type} (fallback : Table V) (f : ℕ → Option (Table V)) (xs : List ℕ) :
    failure (scan fallback (Schedule.fetch f) xs) = xs.find? (fun i => (f i).isNone) := by
  rw [failure_scan]
  induction xs with
  | nil => rfl
  | cons i l ih =>
    rw [List.findSome?_cons,List.find?_cons,← ih,Schedule.fetch]
    cases f i <;> rfl

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P)

theorem prepare_first :
    failure (source h).prepare =
      ((D.schedule A r).levels r).find? (fun i => ((source h).level i).isNone) := by
  rw [← fetch_first ((source h).base 0),Schedule.Source.prepare,Schedule.load]
  cases scan ((source h).base 0) (Schedule.fetch (source h).level)
    ((D.schedule A r).levels r) <;> rfl

def missing (w : Word) := !(items (discardPrefix w)).head?.getD false

noncomputable def missing_machine : PolyComputes (fun x => [missing x]) :=
  FeeBits.not_machine (after (after discardPrefix_computes items_computes) head_computes)

theorem missing_eq {j : ℕ} (a : D.active A r j) [DecidableRel P.G.hard] :
    missing (FeeBits.report h a) = ((source h).level j).isNone := by
  have act : ((D.schedule A r).series r).active j := a
  rw [Schedule.Source.level,dite_eq_left act]
  change missing (FeeBits.report h a) =
    ((selected h j).build (base h j) (h.scene j a)).isNone
  rw [selected,dite_eq_left a,missing,FeeBits.report,LevelBits.saved,
    discardPrefix_pairBits,items_pack]
  cases ((D.raw A r j).trim (base h j) (h.scene j a) A.L).build (base h j) (h.scene j a) <;> rfl
end

/-! Report the earliest failure directly from a descriptor. The encoded option distinguishes no failure from failure at level zero. -/

section
noncomputable def probe (b : ℕ) (run : Word → Word) (w : Word) :=
  missing (run (VisitBits.query b (extractPrefix w) (discardPrefix w)))

noncomputable def probe_machine (b : ℕ) (hb : 0 < b) {run : Word → Word} (m : PolyComputes run) :
    PolyComputes (fun x => [probe b run x]) :=
  let q := VisitBits.query_machine b hb extractPrefix_computes discardPrefix_computes
  after (after q m) missing_machine

noncomputable def detect (b : ℕ) (run : Word → Word) (w : Word) :=
  let env := items w
  let levels := ActiveBits.schedule b (items env) (accum env)
  WordList.Find.run (probe b run) (pairBits (w,levels))

noncomputable def detect_machine (b : ℕ) (hb : 0 < b) {run : Word → Word} (m : PolyComputes run) :
    PolyComputes (detect b run) :=
  let g := after items_computes items_computes
  let path := after items_computes accum_computes
  let levels := ActiveBits.schedule_machine b g path
  let z := after (id_computes.pair levels) (WordList.Find.run_computes (probe_machine b hb m))
  z

theorem uniform_failure (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      run (VisitBits.desc L u) = timeWord (failure (source u.ready).prepare) := by
  obtain ⟨run,⟨m⟩,ok⟩ := QueryBits.uniform_queries b hb
  refine ⟨detect b run,⟨detect_machine b hb m⟩,?_⟩
  intro V ord ft G rel k L x a r u full valid path
  let D := u.data.schedule (chooseScale G.verts.card b) r
  let w := VisitBits.desc L u
  have levels : ActiveBits.schedule b (items (items w)) (accum (items w)) =
      listKey Nat.bits (D.levels r) := by
    simp only [w,VisitBits.desc,items_pack,accum_pack]
    exact ActiveBits.schedule_eq (u := u) hb
  dsimp only [detect]
  rw [levels,listKey,WordList.Find.run_encode,prepare_first,timeWord]
  apply congrArg WordList.Find.optionEncode
  refine MarkBits.find_eq (D.levels r) Nat.bits _ _ ?_
  intro j hj
  have live : u.data.active (chooseScale G.verts.card b) r j := (D.mem_levels r j).mp hj
  rw [probe,extractPrefix_pairBits,discardPrefix_pairBits,VisitBits.query_eq hb L j live,
    ok full valid path j live]
  exact missing_eq u.ready live
end

end Polylog.Exact.FirstBits
