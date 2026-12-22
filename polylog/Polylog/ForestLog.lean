import Polylog.ForestSplice
import Polylog.WalkAt

namespace Polylog.Work.Journal
open Finset
theorem register_failures (J : Journal) (a : Route) :
    (J.register a).failures = J.failures := by
  induction a with
  | nil => rfl
  | cons _ _ ih => exact ih
end Polylog.Work.Journal

namespace Polylog.Fund.Visit
open Shared Work Sheet
variable {V : Type} [LinearOrder V] {A : Scale} {P : Plan V} {r : Request V}
    {L : EventLog V} {J : Journal} {u : Visit A P r} {j : ℕ}

omit [LinearOrder V] in
theorem fresh_report (valid : (u.note j).Valid A J) :
    u.data.report A r j ∉ J.failures :=
  (valid.advanced.newer u.ready.align.params).fresh

omit [LinearOrder V] in
theorem written (u : Visit A P r) (j : ℕ) (J : Journal) :
    ((u.note j).write A J).failures = insert (u.data.report A r j) J.failures := by
  simp only [Notice.write,Journal.record,Journal.register_failures]
  rfl

theorem mass_step [Fintype V] (mass : L.Mass J.failures ((Fintype.card V)^2))
    (loc : u.Located L) (loaded : Loaded u.ready L) (fail : u.blocked j)
    (valid : (u.note j).Valid A J) :
    (L.save u.owner (u.patch j)).Mass ((u.note j).write A J).failures ((Fintype.card V)^2) := by
  obtain ⟨a,_⟩ := fail
  rw [written]
  refine mass.transfer (fresh_report valid) _ _ (suppliers u.ready j).toFinset
    (suppliers_deeper u.ready j) (suppliers_belong u.ready j) (suppliers_count u.ready j a) ?_
  rw [patch,dite_eq_left a,← loc.latest]
  exact splice_count u.ready j loaded a u.tree

end Polylog.Fund.Visit

namespace Polylog.Fund.Lookup
open Shared Work Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {S : Shelf V} {L : EventLog V}
    (h : Generated G b k (pick G b k) S L)
include h

theorem Generated.mass :
    ∃ J : Journal, S.Covers (chooseScale G.verts.card b) (Machine.plan G b k) J ∧
      L.Mass J.failures ((Fintype.card V)^2) ∧ L.length = J.failures.card ∧
      ((chooseScale G.verts.card b).Valid → J.Valid (chooseScale G.verts.card b)) := by
  induction h with
  | start => exact ⟨Journal.start,Shelf.init _ _,EventLog.empty_mass,rfl,Journal.init⟩
  | @next S L x a r u j prev req hit v loc fail step ih =>
    obtain ⟨J,cov,ms,len,ok⟩ := ih
    obtain ⟨valid,rep⟩ := (v.checked cov).repair fail
    refine ⟨_,cov.after rep,Visit.mass_step ms loc (picked hit).supported.loaded fail valid,?_,?_⟩
    · rw [Visit.written,Finset.card_insert_of_notMem (Visit.fresh_report valid),
        EventLog.save,List.length_cons,len]
    · intro scale
      have prior := ok scale
      exact (((u.note j).interrupted _ _ valid prior.closed.root).progress prior).1

theorem Generated.length_lt (v : (chooseScale G.verts.card b).Valid) :
    L.length < (chooseScale G.verts.card b).fuel := by
  obtain ⟨_,_,_,len,ok⟩ := h.mass
  rw [len]
  exact Nat.lt_succ_of_le (ok v).bounded.bound

theorem Generated.latest_size (p : Owner) :
    (L.latest p).size ≤ L.length * (Fintype.card V)^2 := by
  obtain ⟨_,_,ms,_⟩ := h.mass
  exact ms.one p

theorem Generated.read_size (i : ℕ) (p : Owner) :
    (L.read i p).size ≤ min i L.length * (Fintype.card V)^2 := by
  let s := min i L.length
  have le : s ≤ L.length := min_le_right _ _
  obtain ⟨_,past⟩ := h.past le
  have size := past.latest_size p
  rw [EventLog.past_length L le] at size
  change (EventLog.latest p (L.drop (L.length-i))).size ≤ _
  rw [show L.length-i = L.length-s by unfold s; omega]
  exact size

theorem Generated.stored_size (item) (mem : item ∈ L) :
    item.2.size ≤ L.length * (Fintype.card V)^2 := by
  induction h with
  | start => contradiction
  | @next S L x a r u j prev req hit v loc fail step ih =>
    rcases List.mem_cons.mp mem with eq|old
    · subst item
      have gen := Generated.next prev req hit v loc fail step
      have size := gen.latest_size u.owner
      rw [EventLog.stored] at size
      exact size
    · exact (ih old).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

end Polylog.Fund.Lookup

namespace Polylog.Fund.Compute.Good
open Shared Work Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} (h : Good G b k L)
include h

theorem read_size (i : ℕ) (p : Owner) :
    (L.read i p).size ≤ min i L.length * (Fintype.card V)^2 := by
  obtain ⟨J,S,v⟩ := h.memory
  have g : Lookup.Generated G b k (Lookup.pick G b k) S L := v.2.2
  exact g.read_size i p

theorem length_lt : L.length < (chooseScale G.verts.card b).fuel := by
  obtain ⟨J,S,v⟩ := h.memory
  have g : Lookup.Generated G b k (Lookup.pick G b k) S L := v.2.2
  exact g.length_lt (choose_valid h.size h.positive)

theorem root_size : (L.latest none).size ≤ L.length * (Fintype.card V)^2 := by
  obtain ⟨J,S,v⟩ := h.memory
  have g : Lookup.Generated G b k (Lookup.pick G b k) S L := v.2.2
  exact g.latest_size none

end Polylog.Fund.Compute.Good
