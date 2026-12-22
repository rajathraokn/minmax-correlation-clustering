import Polylog.NextRun
import Polylog.StackRun

/-! The reference encoding uses the unique reached visit. Every terminal job has the empty code. An actual failure retains the descriptor and level needed for the retry. -/

namespace Polylog.Exact.TaskBits
open Compile Shared.LP Work Fund Fund.Sheet Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node)
open WordList.Fold
open Fund.Packed (axes bufferWord capture)
open LevelBits (initial initial_eq initial_machine vectorWord)
open VisitBits (desc)
open MarkBits (timeWord)
open Fund.Front (State Job expand pending failure step valid start)
open BinaryArithmetic (value value_bits)
attribute [local irreducible] Model.run jointAnswer Samples.offset
attribute [local instance] OldBits.planHard

section
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V) (x : RootPoint V)

noncomputable def token (a : Address V) (r : Request V) :=
  match Lookup.pick G b k L x a r with
  | none => []
  | some u => desc L u

noncomputable def job (j : Job V) :=
  if j.n = 0 ∨ j.need.small then []
  else pairBits (j.n.bits,token G b k L x j.path j.need)

noncomputable def fault (e : Fault V (Option ℕ)) :=
  pairBits (token G b k L x e.atPath e.need,timeWord e.reason)

variable {G b k L x} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (path : Track G b k L x a r u)

include path

theorem pick_eq : Lookup.pick G b k L x a r = some u := by
  obtain ⟨v,hit,h⟩ := Lookup.picks path
  exact hit.trans (congrArg some (eq_of_heq (Sigma.mk.inj (h.unique path)).2))

theorem token_eq : token G b k L x a r = desc L u := by
  rw [token,pick_eq path]

theorem job_eq (n : ℕ) (large : ¬r.small) :
    job G b k L x ⟨n+1,a,r⟩ = pairBits ((n+1).bits,desc L u) := by
  simp only [job,Nat.succ_ne_zero,large,or_self,ite_false,token_eq path]

theorem fault_eq (i : ℕ) :
    fault G b k L x ⟨a,r,some i⟩ = pairBits (desc L u,timeWord (some i)) := by
  exact congrArg (fun w => pairBits (w,timeWord (some i))) (token_eq path)
end

/-! Decrement the fuel and test the request before invoking the child machine. A skipped ticket still occupies one stack slot, preserving the exact number of transitions. -/

section
def offer (skip : Word → Bool) (child : Word → Word) (w : Word) :=
  let jobWord := extractPrefix w
  let fuel := RouteBits.sub (extractPrefix jobWord) (Nat.bits 1)
  let x := pairBits (discardPrefix jobWord,discardPrefix w)
  if decide (value fuel = 0) then [] else if skip x then [] else pairBits (fuel,child x)

noncomputable def offer_machine {s : Word → Bool} {c : Word → Word}
    (skip : PolyComputes (fun x => [s x])) (child : PolyComputes c) :
    PolyComputes (offer s c) :=
  let n := NatOps.sub (first extractPrefix_computes) (const_computes (Nat.bits 1))
  let x := (second extractPrefix_computes).pair discardPrefix_computes
  let next := n.pair (after x child)
  (NatOps.zero n).cond (const_computes []) ((after x skip).cond (const_computes []) next)

theorem offer_eq (skip : Word → Bool) (child : Word → Word) (n : ℕ) (w t : Word) :
    offer skip child (pairBits (pairBits ((n+1).bits,w),t)) =
      if n = 0 then [] else if skip (pairBits (w,t)) then []
      else pairBits (n.bits,child (pairBits (w,t))) := by
  simp only [offer,extractPrefix_pairBits,discardPrefix_pairBits,RouteBits.sub_eq,
    Nat.add_sub_cancel,value_bits,decide_eq_true_eq]

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem issue_eq (good : Compute.Good G b k L)
    (path : Track G b k L x a r u) {M : Page V} (done : (source u.ready).prepare = .ok M)
    (skip : Word → Bool) (child : Word → Word) (n : ℕ) (t : Ticket V) (mem : t ∈ M.tickets)
    (test : skip (pairBits (desc L u,EmitBits.code t)) =
      decide (M.request (Machine.plan G b k) t).small)
    (next : ∀ {s : Request V} {v : Visit (chooseScale G.verts.card b) (Machine.plan G b k) s},
      u.Child L t s v → child (pairBits (desc L u,EmitBits.code t)) = desc L v) :
    offer skip child (pairBits (pairBits ((n+1).bits,desc L u),EmitBits.code t)) =
      job G b k L x (Front.issue (Machine.plan G b k) n a M t) := by
  rw [offer_eq,test]
  let s := M.request (Machine.plan G b k) t
  by_cases zero : n = 0
  · simp [job,Front.issue,zero]
  by_cases small : s.small
  · simp [job,Front.issue,show (M.request (Machine.plan G b k) t).small from small]
  obtain ⟨v,edge⟩ := u.descend L (LevelBits.reached_paths good path) done mem small
  have large : ¬(M.request (Machine.plan G b k) t).small := small
  simp only [zero,large,ite_false,decide_eq_true_eq,next edge,job,Front.issue,
    or_self,token_eq (path.step edge)]
end

/-! On a successful page the child list is produced by a single map over its tickets. It contains exactly the same jobs as the semantic expansion, in the same order. -/

section
noncomputable def children (b : ℕ) (f : Word → Word) (w : Word) :=
  walk f w (VisitBits.page b (discardPrefix w))

noncomputable def children_machine (b : ℕ) (hb : 0 < b) {f : Word → Word}
    (m : PolyComputes f) : PolyComputes (children b f) :=
  walk_machine m id_computes (after discardPrefix_computes (VisitBits.page_machine b hb))

theorem uniform_children (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      ∀ {M : Page V}, (source u.ready).prepare = .ok M → ∀ n : ℕ,
        run (pairBits ((n+1).bits,desc L u)) =
          listKey (job G b k L x) (M.tickets.map (Front.issue (Machine.plan G b k) n a M)) := by
  obtain ⟨skip,⟨test⟩,s⟩ := TinyBits.uniform_small b hb
  obtain ⟨child,⟨next⟩,c⟩ := NextBits.uniform_child b hb
  refine ⟨children b (offer skip child),⟨children_machine b hb (offer_machine test next)⟩,?_⟩
  intro V ord ft G rel k L x a r u full good path M done n
  rw [children,discardPrefix_pairBits,VisitBits.page_eq full good path done]
  simp only [listKey,List.map_map]
  refine walk_eq M.tickets EmitBits.code _ ?_
  intro t mem
  exact issue_eq good path done skip child n t mem (s full good path done t mem)
    (fun edge => c full good path edge)
end

end Polylog.Exact.TaskBits
