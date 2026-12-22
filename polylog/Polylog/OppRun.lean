import Polylog.IssueRun

/-! Selecting one center from the grouped joint list restores its entire opponent list. All other centers contribute empty lists. -/

namespace Polylog.Exact.OppBits
open Compile Work Fund Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node node_injective)
open ProbeBits (sieve sieve_machine sieve_eq)
attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

section
variable {V : Type} [DecidableEq V]

def matching (l : List (V × V)) (c : V) :=
  (l.filter (fun q => decide (q.1 = c))).map Prod.snd

theorem grouped (cs : List V) (nd : cs.Nodup) (neighbors : V → List V) (c : V) :
    matching (cs.flatMap (fun x => (neighbors x).map (Prod.mk x))) c =
      if c ∈ cs then neighbors c else [] := by
  induction cs with
  | nil => simp [matching]
  | cons x cs ih =>
    obtain ⟨absent,uniq⟩ := List.nodup_cons.mp nd
    have split (l r : List (V × V)) :
        matching (l ++ r) c = matching l c ++ matching r c := by
      rw [matching,List.filter_append,List.map_append]
      rfl
    have one : matching ((neighbors x).map (Prod.mk x)) c =
        if x = c then neighbors x else [] := by
      by_cases h : x = c <;> simp [matching,List.filter_map,Function.comp_def,h]
    rw [List.flatMap_cons,split,one,ih uniq]
    by_cases h : x = c
    · subst x
      simp [absent]
    · simp [h,Ne.symm h]

def pairs (F : Scene V) (T : Table V) := (T.pairOrder F).map Subtype.val

theorem matching_eq (F : Scene V) (T : Table V) (nd : F.order.Nodup) (c : V)
    (mem : c ∈ (F.order.filter (IssueBits.keep F T)).dedup) :
    matching (pairs F T) c = opponents F c := by
  rw [pairs,IssueBits.order_rows F T nd,grouped _ (List.nodup_dedup _) (opponents F) c,ite_eq_left mem]

theorem occurs (F : Scene V) (T : Table V) (nd : F.order.Nodup)
    {q : V × V} (mem : q ∈ pairs F T) :
    q.1 ∈ (F.order.filter (IssueBits.keep F T)).dedup ∧ q.2 ∈ opponents F q.1 := by
  rw [pairs,IssueBits.order_rows F T nd] at mem
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  exact ⟨hc,hv⟩
end

/-! The encoded row is a stable filter of the existing pair table, followed by projection on its second coordinate. -/

section
def selected (x : Word) :=
  Agree.test (pairBits (extractPrefix (discardPrefix x),extractPrefix x))

noncomputable def selected_machine : PolyComputes (fun w => [selected w]) :=
  after ((first discardPrefix_computes).pair extractPrefix_computes) Agree.machine

def project (x : Word) := discardPrefix (discardPrefix x)

noncomputable def project_machine : PolyComputes project := second discardPrefix_computes

noncomputable def read (cs c : Word) := walk project [] (sieve selected c cs)

noncomputable def read_machine {a b : Word → Word} (cs : PolyComputes a) (c : PolyComputes b) :
    PolyComputes (fun w => read (a w) (b w)) :=
  walk_machine project_machine (const_computes []) (sieve_machine selected_machine c cs)

variable {V : Type} [LinearOrder V] [Fintype V]

theorem read_eq (l : List (V × V)) (c : V) :
    read (listKey (duo node node) l) (node c) = listKey node (matching l c) := by
  have keep := sieve_eq (f := selected) (env := node c) (duo node node) l
    (fun q => decide (q.1 = c)) (by
      intro q _
      simp only [selected,duo,extractPrefix_pairBits,discardPrefix_pairBits,Agree.pair,
        node_injective.eq_iff])
  rw [read,keep,matching]
  conv_rhs => rw [listKey,List.map_map]
  refine walk_eq _ _ (node ∘ Prod.snd) ?_
  intro q _
  simp only [project,discardPrefix_pairBits,duo,Function.comp_apply]
end

/-! Look up the opponent only after selecting the center. This rank can differ from the query index used in the journal. -/

section
noncomputable def rank (cs q : Word) :=
  JointBits.index (discardPrefix q) (read cs (extractPrefix q))

noncomputable def rank_machine {a b : Word → Word} (cs : PolyComputes a) (q : PolyComputes b) :
    PolyComputes (fun w => rank (a w) (b w)) :=
  JointBits.index_machine (second q) (read_machine cs (first q))

variable {V : Type} [LinearOrder V] [Fintype V] (F : Scene V) (T : Table V)

theorem rank_eq (nd : F.order.Nodup) {q : V × V} (mem : q ∈ pairs F T) :
    rank (listKey (duo node node) (pairs F T)) (duo node node q) =
      ((opponents F q.1).idxOf q.2).bits := by
  obtain ⟨c,v⟩ := occurs F T nd mem
  have left : extractPrefix (duo node node q) = node q.1 := extractPrefix_pairBits _ _
  have right : discardPrefix (duo node node q) = node q.2 := discardPrefix_pairBits _ _
  rw [rank,left,right,read_eq,matching_eq F T nd _ c]
  exact JointBits.index_eq node node_injective v
end

end Polylog.Exact.OppBits
