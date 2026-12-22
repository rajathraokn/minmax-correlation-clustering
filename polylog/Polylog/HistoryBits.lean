import Polylog.DecodedBits
import Polylog.ForestRows
import Polylog.JointInput
import Polylog.BatchLevel

/-! Uniform bounds for both decoders. No coefficient depends on an
earlier optimizer's point. In particular the bit bound is not iterated
with the depth of a branch. -/
namespace Polylog.Fund.Compute.Good
open Work Shared Shared.LP Sheet Finset Exact
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k q : ℕ} {L : EventLog V}

def rootBits (A : Scale) (n e : ℕ) :=
  let r := mainRows n (forestLimit n A.fuel) A.meshSize
  Model.resultBits r (r * (allowanceRows n + 2*n^2))
    (Model.denseDigits n (n^2) (matrixDigits (rowDigits n e) (A.L*(A.ν+157))))

def levelBits (A : Scale) (n e : ℕ) :=
  let r := jointRows n n n (n^2) (forestLimit n A.fuel) A.meshSize
  let a := n*(n^2*n)
  Model.resultBits r (r * (allowanceRows n + 2*a))
    (Model.denseDigits n a (matrixDigits (rowDigits n (jointDigits A e)) (A.L*(A.ν+157))))

def outputBits (A : Scale) (n e : ℕ) := rootBits A n e + levelBits A n e

variable (good : Good G b k L) (input : Units.InputHeight G q)
    (full : G.verts = univ) (budget : k ≤ Units.hi G)

attribute [local irreducible] Model.run
include good input full budget

theorem root_bits (i : ℕ) :
    let A := chooseScale G.verts.card b
    AnswerFits (outputBits A (Fintype.card V) (Units.endDigits G q))
      (rootAnswer G (k / Units.den G) L.seed.root A.meshSize i) := by
  let T := L.seed.root i
  let A := chooseScale G.verts.card b
  let n := Fintype.card V
  have ht := root_input input full budget good.size good.positive T
  have size : T.size ≤ forestLimit n A.fuel :=
    (good.read_size i none).trans (Nat.mul_le_mul_right _
      ((min_le_right ..).trans good.length_lt.le))
  have r : mainRows n T.size A.meshSize ≤ mainRows n (forestLimit n A.fuel) A.meshSize := by
    unfold mainRows rowsFor
    gcongr
  have le : G.verts.card^2 ≤ n^2 := Nat.pow_le_pow_left (card_le_univ G.verts) 2
  apply (main_bits ht).mono
  refine le_trans ?_ (Nat.le_add_right (rootBits A n (Units.endDigits G q)) _)
  apply Model.more_bits ((main_bound G _ T A.meshSize).trans r)
  · rw [Fintype.card_coe]
    exact (root_columns G _ T _).trans
      (Nat.mul_le_mul r (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _))
  · unfold Model.denseDigits
    gcongr

variable {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (path : Track G b k L x a r u) {j : ℕ}
    (live : u.data.active (chooseScale G.verts.card b) r j)
include path

theorem raw_bits (i : ℕ) :
    let A := chooseScale G.verts.card b
    let S := u.data.raw A r j
    AnswerFits (outputBits A (Fintype.card V) (Units.endDigits G q))
      (S.allAnswers (base u.ready j) (u.ready.scene j live) i) := by
  let A := chooseScale G.verts.card b
  let n := Fintype.card V
  let S := u.data.raw A r j
  let Y := S.Y i
  let F := (u.data.schedule A r).scene r j
  let T := base u.ready j
  let W := T.form (u.ready.scene j live)
  let order := T.pairOrder F
  let X := S.nets T F i
  let f := forestLimit n A.fuel
  have size (w) : (X w).size ≤ f := good.raw_size path j i w.val
  have ht := path.joint_input input full budget live Y order X
  have y : Y.card ≤ n := card_le_univ _
  have t : W.T.card ≤ n := card_le_univ _
  have length : order.length ≤ n^2 := T.all_pairs_bound F
  have rle : jointRows n Y.card W.T.card order.length f A.meshSize ≤
      jointRows n n n (n^2) f A.meshSize := by
    unfold jointRows
    gcongr
  have le : Y.card*(order.length*Y.card) ≤ n*(n^2*n) :=
    Nat.mul_le_mul y (Nat.mul_le_mul length y)
  apply (many_bits ht).mono
  refine le_trans ?_ (Nat.le_add_left (levelBits A n (Units.endDigits G q)) _)
  apply Model.more_bits ((many_bound W Y order X f A.meshSize size).trans rle)
  · rw [Fintype.card_coe]
    exact (joint_columns W Y order X f A.meshSize size).trans
      (Nat.mul_le_mul rle (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _))
  · unfold Model.denseDigits
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 le) _))

theorem selected_bits (i : ℕ) :
    let A := chooseScale G.verts.card b
    AnswerFits (outputBits A (Fintype.card V) (Units.endDigits G q))
      ((selected u.ready j).allAnswers (base u.ready j) (u.ready.scene j live) i) := by
  unfold selected
  rw [dite_eq_left live,Samples.trim,Samples.shifted_answers]
  exact good.raw_bits input full budget path live _

end Polylog.Fund.Compute.Good
