import Polylog.OutputBits

/-! Inspect a decoded atom directly, including columns which the LP
did not use. Evaluating a general affine expression is unnecessary. -/
namespace Polylog.Shared.LP
open Exact OAI.MetricKMedianRecovery.RationalHeight
variable {V I J : Type} {k : ℕ}

def AnswerFits (k : ℕ) (a : Answer I) :=
  ∀ i, NumBits k ((result a).1 i) ∧ NumBits k ((result a).2 i)

theorem AnswerFits.mono {a : Answer I} {d : ℕ} (ht : AnswerFits k a)
    (le : k ≤ d) : AnswerFits d a :=
  fun i => ⟨(ht i).1.mono le,(ht i).2.mono le⟩

theorem AnswerFits.clock {a : Answer I} (ht : AnswerFits k a) (S : Finset I) :
    NumBits (1+S.card*(k+1)) (Grid.value S (result a).2) := by
  have two : NumBits 1 2 := by
    simpa using natCast 2 1 (by decide)
  unfold Grid.value
  rw [← Finset.sum_attach,Finset.attach_eq_univ]
  have h := OAI.MetricKMedianRecovery.RationalHeight.sum
    (fun i : ↥S => (result a).2 i.val) k (fun i => (ht _).2)
  rw [Fintype.card_coe] at h
  exact two.mul h

def MemoryFits (k : ℕ) (z : Memory V) := ∀ v, NumBits k (read z v)

theorem decode_fits [DecidableEq V] (L : Rows V) {x : ↥(columns L) → ℚ}
    (ht : ∀ i, NumBits k (x i)) : MemoryFits k (decode L x) := by
  have all (v : Var V) : NumBits k (if h : v ∈ columns L then x ⟨v,h⟩ else 0) := by
    split
    · exact ht _
    · exact zero _
  intro v
  cases v with
  | mass i => exact all (.mass i)
  | entry i u w => exact all (.entry i u w)

namespace Model
variable [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

theorem run_bits {h : ℕ} (ht : D.DenseHeight m h)
    (pointwise : ∀ {k} {z : Memory V}, MemoryFits k z → ∀ i, NumBits k (D.point z i)) :
    AnswerFits (resultBits (D.dataRows m).length (Fintype.card (D.Col m)) h) (D.run m) := by
  rw [run,ellipsoid,runBox]
  cases (D.logCalls m UnitBox.decideBox).1 with
  | none => exact fun _ => ⟨zero _,zero _⟩
  | some s =>
    have bits := decode_fits (D.dataRows m) (D.bird_bits m ht s)
    intro i
    refine ⟨pointwise bits i,?_⟩
    change NumBits _ (D.slack (decode (D.dataRows m) (D.recoverByBird m s)) i)
    rw [slack,q,Aff.eval_mass]
    exact bits (.mass (slot 1 (D.order.idxOf i)))

end Model

variable [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {B : ℚ} {m h : ℕ} {T : Net V}

theorem main_bits (ht : (mainModel G B T).DenseHeight m h) :
    let D := mainModel G B T
    AnswerFits (Model.resultBits (D.dataRows m).length (Fintype.card (D.Col m)) h) (D.run m) := by
  apply Model.run_bits _ _ ht
  intro k z hz i
  simp only [Model.point,Model.value,mainModel,Aff.eval_entry,Function.comp_apply]
  exact hz (.entry (slot 0 0) i.1 i.2)

variable [DecidableEq J] {A : Form V J} {Y : Finset V}
    {order : List ↥A.I} {forest : ↥A.I → Net V}

theorem many_bits (ht : (manyModel A Y order forest).DenseHeight m h) :
    let D := manyModel A Y order forest
    AnswerFits (Model.resultBits (D.dataRows m).length (Fintype.card (D.Col m)) h) (D.run m) := by
  apply Model.run_bits _ _ ht
  intro k z hz i
  have entry (p : ℕ) (u v : V) : NumBits k ((z p).x u v) := hz (.entry p u v)
  simp only [Model.point,Model.value,manyModel]
  split
  · rw [Aff.eval_entry,Function.comp_apply]
    exact entry _ _ _
  · rw [Aff.eval_lit]
    exact zero _

end Polylog.Shared.LP
