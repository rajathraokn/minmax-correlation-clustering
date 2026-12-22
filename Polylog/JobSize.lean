import Polylog.TemplateSize

namespace Polylog.Shared.LP.Model
open Exact Exact.Votes Exact.Faces
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

theorem plan_query_size {h : ℕ} (ht : D.DenseHeight m h) (bs : List Bool) :
    ((D.plan m).query bs).length ≤
      bitsPerQuery (D.dataRows m).length (Fintype.card (D.Col m)) h := by
  let s := replayMask (D.schedule m) (D.thresholdCap m) bs
  have b := (D.integral m).fixed_bits (D.integral m).peak_small
    (D.cap_bound m ht) s.1 s.2 (replay_le _ _ _)
  simp only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_unit,
    Id,Fintype.card_fin] at b
  rw [plan,(D.integral m).template_query _ _ _ _ (D.flags_nodup m) (D.covers m)]
  exact D.message_size m h _ b

def jobLimit (r n h : ℕ) := Layout.inputLimit (bitsPerQuery r n h + queryLimit r n h)

theorem job_size {h : ℕ} (ht : D.DenseHeight m h) :
    (Layout.programInput (D.job m)).length ≤
      jobLimit (D.dataRows m).length (Fintype.card (D.Col m)) h := by
  let n := Fintype.card (D.Col m)
  let r := (D.dataRows m).length
  let b := bitsPerQuery r n h + queryLimit r n h
  have le : (D.schedule m).length ≤ b :=
    (Nat.le_succ _).trans ((D.schedule_size m ht).trans (Nat.le_add_left _ _))
  apply Layout.program_size (b := b) _ _ le
  apply Program.template_size _ _ _ _ _ _ le
  · intro bs
    exact (D.plan_query_size m ht bs).trans (Nat.le_add_right _ _)
  · have c := Gram.cap_le (Fintype.card (D.Id m ⊕ D.Col m)) n (Clear.digits n h)
      (D.cap_bound m ht)
    apply c.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [Fintype.card_sum,Fintype.card_fin]
    dsimp only [b,r,n,queryLimit]
    omega

noncomputable def phaseWork (r n h : ℕ) :=
  (run_machine Layout.askBits Layout.ask_machine).time.eval (jobLimit r n h)

theorem decision_time {h : ℕ} (ht : D.DenseHeight m h) :
    (run_machine Layout.askBits Layout.ask_machine).time.eval
      (Layout.programInput (D.job m)).length ≤
      phaseWork (D.dataRows m).length (Fintype.card (D.Col m)) h :=
  OAI.MetricKMedianRecovery.BitMachine.polynomial_monotone _ (D.job_size m ht)

end Polylog.Shared.LP.Model
