import Polylog.StaticScale
import Polylog.Reference

namespace Polylog.Shared.LP.Model
open Exact Exact.Faces
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

def fixedAsk (s : Finset (D.Id m ⊕ D.Col m)) (j : ℕ) :=
  D.ask m UnitBox.decideBox ((D.integral m).fixed (D.cap m) s j)

def thresholdCap := Program.cutoff (D.Id m) (D.Col m) (D.cap m)
def schedule := offers (D.flags m) (D.thresholdCap m)

def oneScan := scanOffers (D.flags m) (D.fixedAsk m) (D.thresholdCap m)

theorem oneScan_eq : D.oneScan m = (D.logCalls m UnitBox.decideBox).1 :=
  (D.integral m).scan_fixed (D.integral m).peak_small (D.flags m) _
    (D.ask_correct m UnitBox.decideBox UnitBox.decideBox_correct)

def runScan :=
  (((D.oneScan m).map (D.recoverByBird m)).map (decode (D.dataRows m))).map D.output

theorem runScan_eq : D.runScan m = D.run m := by
  rw [runScan,oneScan_eq]
  rfl

theorem schedule_size {h : ℕ} (ht : D.DenseHeight m h) :
    (D.schedule m).length + 1 ≤
      queryLimit (D.dataRows m).length (Fintype.card (D.Col m)) h := by
  have l := Gram.levels (Fintype.card (D.Id m ⊕ D.Col m)) (Fintype.card (D.Col m))
    (Clear.digits (Fintype.card (D.Col m)) h) (D.cap_bound m ht)
  change Nat.clog 2 (D.thresholdCap m+1) ≤ _ at l
  rw [Fintype.card_sum,Fintype.card_fin] at l
  rw [schedule,offers_length,flags_length,queryLimit]
  omega

end Polylog.Shared.LP.Model
