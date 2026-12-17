import CorrelationClustering.AstraDeviceSignStage

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def signInput (cs : List (Fin n)) (qs : List RadiusQuery) (d : ℕ) (t z v : Tape) : Four Tape :=
  (signHeads qs (signDens qs),false::(unary d ++ false::protect (writtenIds cs [false]).reverse t),
    false::(unary n ++ false::z),v)

def signWork (qs : List RadiusQuery) := signTime qs+1+denTime qs

theorem sign_batch (cs : List (Fin n)) (qs : List RadiusQuery) (d : ℕ) (t z v : Tape) :
    Stops stageSign (.next,signInput cs qs d t z v)
      (.den,limitInput cs qs d t z v) (signWork qs) := by
  let y := false::(unary d ++ false::protect (writtenIds cs [false]).reverse t)
  let u := unary n ++ false::z
  have g := sign_controls qs (signDens qs) y (false::u) v
  rw [show pushChunk (qs.map radiusSign) (false::u) =
    protect (qs.map radiusSign).reverse u from (tagged_protect _ _).symm] at g
  exact ⟨(drive_join _ g _).trans (sign_feeds qs (limitControls qs y) _ v),rfl⟩

theorem sign_work (qs : List RadiusQuery) :
    signWork qs + 1 ≤ limitWork qs + 2 := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    have h : signFee q + (6*radiusWidth q+3) ≤ limitFee q+2 := by
      unfold signFee limitFee productTime
      omega
    unfold signWork signTime denTime limitWork at *
    simp only [List.map_cons,List.sum_cons] at *
    omega

#print axioms sign_batch
#print axioms sign_work
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
