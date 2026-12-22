import Polylog.PackRows
import Polylog.MaskOffer

/-! Compile each optional equation into a choice of two row strings.
Both signs use the very same bit. Ordinary inequalities never change. -/
namespace Polylog.Exact.Faces.Program
open Votes
open UnitBox (line)
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (P : Program I K) (M : ℕ) (ks : List K) (order : List (I ⊕ K))

def slot (p : Bool × (I ⊕ K)) : Choice :=
  ⟨(prices (cutoff I K M)).length + order.idxOf p.2,
    line ks (P.fixed M {p.2} 0) (.inr (.inl p)),
    line ks (P.fixed M ∅ 0) (.inr (.inl p))⟩

theorem same_slot {s t : Finset (I ⊕ K)} (j k : ℕ) (p : Bool × (I ⊕ K))
    (h : p.2 ∈ s ↔ p.2 ∈ t) :
    line ks (P.fixed M s j) (.inr (.inl p)) =
      line ks (P.fixed M t k) (.inr (.inl p)) := by
  rcases p with ⟨b,i⟩
  change i ∈ s ↔ i ∈ t at h
  have eq : P.matrix s i = P.matrix t i := by
    funext a
    simp only [matrix,Matrix.of_apply,h]
  have rhs : P.target s i = P.target t i := by simp only [target,h]
  cases b <;> simp only [line,UnitBox.coeffs,fixed,Question.rescale,question,
    Matrix.of_apply,weights,bias,eq,rhs]

theorem slot_eq (bs : List Bool) (s : Finset (I ⊕ K)) (j : ℕ)
    (h : ∀ i, i ∈ s ↔ enabled bs ((prices (cutoff I K M)).length + order.idxOf i) = true)
    (p : Bool × (I ⊕ K)) :
    chosen bs (P.slot M ks order p) = line ks (P.fixed M s j) (.inr (.inl p)) := by
  rw [chosen]
  by_cases ok : enabled bs (P.slot M ks order p).index = true
  · rw [ite_eq_left ok]
    apply P.same_slot M ks (s := {p.2}) 0 j p
    exact iff_of_true (Finset.mem_singleton_self _) ((h _).mpr ok)
  · rw [ite_eq_right ok]
    apply P.same_slot M ks (s := ∅) 0 j p
    exact iff_of_false (Finset.notMem_empty _) (fun mem => ok ((h _).mp mem))

def baseWords (rs : List I) :=
  rs.map fun i => line ks (P.fixed M ∅ 0) (.inl i)

def chargeWord :=
  UnitBox.coeffs ks ((P.fixed M ∅ 0).A (.inr (.inr ())))

def entries (rs : List I) (order : List (I ⊕ K)) : List (Index I K) :=
  rs.map Sum.inl ++ (([false,true] ×ˢ order).map fun p => Sum.inr (Sum.inl p)) ++
    [Sum.inr (Sum.inr ())]

def template (rs : List I) : Layout :=
  ⟨UnitBox.start (entries rs order).length ks.length ++
    OAI.MetricKMedianRecovery.BitMachine.WordList.encode (P.baseWords M ks rs),
    ([false,true] ×ˢ order).map (P.slot M ks order),cutoff I K M,P.chargeWord M ks,
    amounts (prices (cutoff I K M)) 0⟩

end Polylog.Exact.Faces.Program
