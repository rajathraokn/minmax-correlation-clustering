import Polylog.SeedMachine

namespace Polylog.Shared.LP.Model
open Exact Exact.Votes Exact.Faces
open Turing OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

noncomputable def seed := Seed.encode (D.dimensionWord m) (D.plan m) (D.formTask m).table

theorem initial_fee : context (Scales.run (D.dimensionWord m)) = (D.plan m).cap.bits := by
  rw [scale_eq,scaleWord,context_pack]
  rfl

theorem marker_count :
    (D.plan m).cap.bits.length + (items (D.dimensionWord m)).length +
      (context (D.dimensionWord m)).length = (D.schedule m).length := by
  have cap : (D.plan m).cap = D.thresholdCap m := rfl
  rw [cap,Debit.lengths,schedule,offers_length,flags_length,dimensionWord,Scales.input,
    items_pack,context_pack,List.length_replicate,List.length_replicate,Nat.add_assoc]

theorem pack_seed : Seed.whole (D.seed m) = (D.formTask m).encode := by
  have l := Seed.layout_eq (D.dimensionWord m) (D.plan m) (D.formTask m).table
    (D.initial_fee m) rfl
  have s := Seed.steps_eq (D.dimensionWord m) (D.plan m) (D.formTask m).table
    (D.initial_fee m)
  rw [marker_count] at s
  rw [Seed.whole,seed,l,s,Seed.encode,accum_pack]
  rfl

theorem seed_result : Seed.run (D.seed m) = vectorCode (coordinates (D,m)) := by
  rw [Seed.run,Function.comp_apply,pack_seed]
  exact coordinates_correct (D,m)

noncomputable def seedMachine :
    TM2ComputableInPolyTime (fun p : Model V I × ℕ => p.1.seed p.2)
      vectorCode coordinates :=
  Seed.machine.reencode _ _ (fun p => p.1.seed_result p.2)

theorem seed_polynomial : Nonempty
    (TM2ComputableInPolyTime (fun p : Model V I × ℕ => p.1.seed p.2)
      vectorCode coordinates) := ⟨seedMachine⟩

end Polylog.Shared.LP.Model
