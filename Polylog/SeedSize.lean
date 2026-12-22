import Polylog.SeedModel

namespace Polylog.Exact.Votes.Seed
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

theorem size (d : Word) (p : Layout) (k : ℕ) (t : Columns) :
    (encode d p t).length ≤ 2*d.length +
      (Task.encode ⟨(p,k),t⟩).length + 2 := by
  simp only [encode,Task.encode,Layout.programInput,input,pairBits_length,
    Layout.encode,WordList.Fold.length_pack]
  omega

end Polylog.Exact.Votes.Seed

namespace Polylog.Shared.LP.Model
open Exact Exact.Votes
open OAI.MetricKMedianRecovery.BitMachine
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

def seedBits (r n h : ℕ) := 2*(2*r+2*n+Clear.digits n h+3)+optimizerBits r n h+2

theorem seed_size {h : ℕ} (ht : D.DenseHeight m h) :
    (D.seed m).length ≤ seedBits (D.dataRows m).length (Fintype.card (D.Col m)) h := by
  apply (Seed.size _ _ (D.schedule m).length _).trans
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (D.dimension_length m ht)) (D.optimizer_size m ht)) _

noncomputable def seedWork (r n h : ℕ) := Seed.machine.time.eval (seedBits r n h)

theorem seed_time {h : ℕ} (ht : D.DenseHeight m h) :
    Seed.machine.time.eval (D.seed m).length ≤
      seedWork (D.dataRows m).length (Fintype.card (D.Col m)) h :=
  polynomial_monotone _ (D.seed_size m ht)

end Polylog.Shared.LP.Model
