import Polylog.FactorRun

/-! The original strict improvement rule keeps the earliest minimizer. This permits a search on a table of already computed scores. -/

namespace Polylog.Exact.ScoreBits
open Compile Work Fund
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open Fund.Packed (rational rational_eq rational_length)
open Fund.Packed.Numeric (scalars input_bits sumWords sum_machine sum_correct)
open BinaryRational (encode)
open JointBits (mul mul_machine mul_eq scale scale_machine scale_eq)
open ProbeBits (leQ leQ_machine leQ_eq)
open ReadBits (firstCode firstCode_machine firstCode_eq everyRow everyRow_machine everyRow_eq)
attribute [local irreducible] WordList.mapWith

section
theorem best_earlier (f : ℕ → ℚ) (n i : ℕ) (h : i < best f n) :
    f (best f n) < f i := by
  induction n with
  | zero => exact (Nat.not_lt_zero i h).elim
  | succ n ih =>
    rw [best] at h ⊢
    dsimp only at h ⊢
    by_cases small : f n < f (best f n)
    · rw [ite_eq_left small] at h ⊢
      exact small.trans_le (best_le f h)
    · rw [ite_eq_right small] at h ⊢
      exact ih h

def minimal (f : ℕ → ℚ) (n i : ℕ) :=
  (List.range n).all fun j => decide (f i ≤ f j)

theorem minimal_first (f : ℕ → ℚ) {n : ℕ} (pos : 0 < n) :
    (List.range n).find? (minimal f n) = some (best f n) := by
  have inside := best_lt f pos
  rw [List.find?_range_eq_some]
  refine ⟨?_,List.mem_range.mpr inside,fun i hi => ?_⟩
  · exact List.all_eq_true.mpr (fun j hj => decide_eq_true (best_le f (List.mem_range.mp hj)))
  · simp only [minimal,Bool.not_eq_true',List.all_eq_false,List.mem_range]
    refine ⟨best f n,inside,?_⟩
    simpa using best_earlier f n i hi
end

/-! Each candidate carries its original index and exact rational score. Pairwise comparisons need no lookup in the source tables. -/

section
def priced (f : ℕ → ℚ) (i : ℕ) := pairBits (i.bits,encode (f i))

def beats (w : Word) :=
  leQ (discardPrefix (extractPrefix w)) (discardPrefix (discardPrefix w))

noncomputable def beats_machine : PolyComputes (fun w => [beats w]) :=
  leQ_machine (second extractPrefix_computes) (second discardPrefix_computes)

noncomputable def leastRow (w : Word) :=
  everyRow beats (discardPrefix w) (extractPrefix w)

noncomputable def leastRow_machine : PolyComputes (fun w => [leastRow w]) :=
  everyRow_machine beats_machine discardPrefix_computes extractPrefix_computes

theorem leastRow_eq (f : ℕ → ℚ) (n i : ℕ) :
    leastRow (pairBits (listKey (priced f) (List.range n),priced f i)) = minimal f n i := by
  rw [leastRow,discardPrefix_pairBits,extractPrefix_pairBits,minimal]
  apply everyRow_eq
  intro j _
  simp only [beats,priced,extractPrefix_pairBits,discardPrefix_pairBits,leQ_eq]

noncomputable def leastIndex (rows : Word) :=
  extractPrefix (firstCode leastRow rows rows).tail

noncomputable def leastIndex_machine : PolyComputes leastIndex :=
  first (after (firstCode_machine leastRow_machine id_computes id_computes)
    WordOperations.tail_computes)

theorem leastIndex_eq (f : ℕ → ℚ) (n : ℕ) :
    leastIndex (listKey (priced f) (List.range n)) = (best f n).bits := by
  rw [leastIndex,firstCode_eq (priced f) (List.range n) (minimal f n)
    (fun i _ => leastRow_eq f n i)]
  cases n with
  | zero => rfl
  | succ n =>
    rw [minimal_first f (Nat.succ_pos n)]
    exact extractPrefix_pairBits _ _
end

/-! The score producer only needs to be correct for the requested range. Both the outer sweep and each local offset selection use this program. -/

section
def attachScore (measure : Word → Word) (w : Word) :=
  pairBits (discardPrefix w,measure w)

noncomputable def minimize (measure : Word → Word) (env keys : Word) :=
  leastIndex (walk (attachScore measure) env keys)

noncomputable def minimize_machine {f a b : Word → Word} (m : PolyComputes f)
    (env : PolyComputes a) (keys : PolyComputes b) :
    PolyComputes (fun w => minimize f (a w) (b w)) :=
  after (walk_machine (discardPrefix_computes.pair m) env keys) leastIndex_machine

theorem minimize_eq {measure : Word → Word} {env : Word} (f : ℕ → ℚ) (n : ℕ)
    (ok : ∀ i < n, measure (pairBits (env,i.bits)) = encode (f i)) :
    minimize measure env (listKey Nat.bits (List.range n)) = (best f n).bits := by
  rw [minimize,← leastIndex_eq]
  congr 1
  refine walk_eq (List.range n) Nat.bits (priced f) ?_
  intro i hi
  rw [attachScore,discardPrefix_pairBits,ok i (List.mem_range.mp hi),priced]
end

end Polylog.Exact.ScoreBits
