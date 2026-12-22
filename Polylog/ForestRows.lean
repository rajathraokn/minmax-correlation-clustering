import Polylog.ForestLog
import Polylog.Columns
import Polylog.CommonLevel

namespace Polylog.Fund.EventLog
open Shared Work
variable {V : Type}

def weight (L : EventLog V) := (L.map fun p => p.2.size).sum

theorem weight_bound (L : EventLog V) {c : ℕ} (ht : ∀ p ∈ L, p.2.size ≤ c) :
    L.weight ≤ L.length * c := by
  induction L with
  | nil => simp [weight]
  | cons p t ih =>
    have h := ih (fun q mq => ht q (List.mem_cons_of_mem _ mq))
    rw [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add h (ht p (List.mem_cons_self ..))

end Polylog.Fund.EventLog

namespace Polylog.Fund.Compute.Good
open Work Shared Shared.LP Sheet Finset
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} (h : Good G b k L)

def forestLimit (n f : ℕ) := f * n^2

include h
theorem weight :
    let f := (chooseScale G.verts.card b).fuel
    L.weight ≤ f * forestLimit (Fintype.card V) f := by
  obtain ⟨J,S,v⟩ := h.memory
  have g : Lookup.Generated G b k (Lookup.pick G b k) S L := v.2.2
  exact (L.weight_bound g.stored_size).trans
    (Nat.mul_le_mul h.length_lt.le (Nat.mul_le_mul_right _ h.length_lt.le))

theorem main_dimensions :
    let n := Fintype.card V
    let A := chooseScale G.verts.card b
    let D := mainModel G (k / Units.den G) (L.latest none)
    let rows := mainRows n (forestLimit n A.fuel) A.meshSize
    (D.dataRows A.meshSize).length ≤ rows ∧
      Fintype.card (D.Col A.meshSize) ≤ rows * (allowanceRows n + 2*n^2) := by
  let A := chooseScale G.verts.card b
  let n := Fintype.card V
  have size := h.root_size.trans (Nat.mul_le_mul_right _ h.length_lt.le)
  have increase : mainRows n (L.latest none).size A.meshSize ≤
      mainRows n (forestLimit n A.fuel) A.meshSize := by
    unfold mainRows rowsFor forestLimit
    gcongr
  refine ⟨(main_bound G _ _ _).trans increase,?_⟩
  rw [Fintype.card_coe]
  apply (root_columns G (k / Units.den G) (L.latest none) A.meshSize).trans
  exact Nat.mul_le_mul increase (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_univ G.verts) 2)) _)

variable {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (path : Track G b k L x a r u)
include path

theorem raw_size (j i : ℕ) (p : V × V) :
    let A := chooseScale G.verts.card b
    ((u.data.raw A r j).forest i p).size ≤ forestLimit (Fintype.card V) A.fuel := by
  have ok := path.supported
  dsimp only
  rw [raw_log u.ready j ok.replay ok.loaded.1,roster]
  split
  · exact (h.read_size _ _).trans (Nat.mul_le_mul_right _ ((min_le_right ..).trans h.length_lt.le))
  · exact Nat.zero_le _

theorem selected_size (j i : ℕ) (p : V × V) :
    ((selected u.ready j).forest i p).size ≤
      forestLimit (Fintype.card V) (chooseScale G.verts.card b).fuel := by
  rw [selected]
  split
  · unfold Samples.trim Samples.afterAt
    exact h.raw_size path j _ p
  · exact h.raw_size path j i p

theorem joint_dimensions {j : ℕ} (live : u.data.active (chooseScale G.verts.card b) r j)
    (Y : Finset V) (i : ℕ) :
    let n := Fintype.card V
    let A := chooseScale G.verts.card b
    let F := (u.data.schedule A r).scene r j
    let T := base u.ready j
    let D := manyModel (T.form (u.ready.scene j live)) Y (T.pairOrder F)
      ((selected u.ready j).nets T F i)
    let rows := jointRows n n n (n^2) (forestLimit n A.fuel) A.meshSize
    (D.dataRows A.meshSize).length ≤ rows ∧
      Fintype.card (D.Col A.meshSize) ≤ rows * (allowanceRows n + 2*(n*(n^2*n))) := by
  let A := chooseScale G.verts.card b
  let n := Fintype.card V
  let F := (u.data.schedule A r).scene r j
  let T := base u.ready j
  let W := T.form (u.ready.scene j live)
  let order := T.pairOrder F
  let X := (selected u.ready j).nets T F i
  let f := forestLimit n A.fuel
  have size (q) : (X q).size ≤ f := h.selected_size path j i q.val
  have y : Y.card ≤ n := card_le_univ _
  have t : W.T.card ≤ n := card_le_univ _
  have length : order.length ≤ n^2 := T.all_pairs_bound F
  have increase : jointRows n Y.card W.T.card order.length f A.meshSize ≤
      jointRows n n n (n^2) f A.meshSize := by
    unfold jointRows
    gcongr
  refine ⟨(many_bound W Y order X f A.meshSize size).trans increase,?_⟩
  rw [Fintype.card_coe]
  apply (joint_columns W Y order X f A.meshSize size).trans
  apply Nat.mul_le_mul increase
  gcongr
  exact length

end Polylog.Fund.Compute.Good
