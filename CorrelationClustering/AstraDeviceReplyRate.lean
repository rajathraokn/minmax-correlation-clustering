import CorrelationClustering.AstraDeviceReplyBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem reply_rate (q : RadiusQuery) :
    replyFee q + 2*(alignTop q []).length + 2*(protect (alignDen q) []).length ≤
      2*(limitFee q+2) := by
  have hw : q.2.natAbs.size ≤ radiusWidth q := Nat.le_add_left _ _
  have hx : q.1.num.natAbs.size ≤ radiusWidth q :=
    le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  have hy : q.1.den.size ≤ radiusWidth q :=
    le_trans (le_max_right _ _) (Nat.le_add_right _ _)
  simp only [replyFee,alignTop,alignDen,List.length_cons,protect_length,
    List.length_reverse,field_length,List.length_nil,limitFee,productTime]
  omega

theorem reply_work (qs : List RadiusQuery) : replyWork qs + 1 ≤ 4*(limitWork qs+2) := by
  have h : replyTime qs + 2*(replyTop qs).length + 2*(replyDen qs).length ≤ 2*limitWork qs := by
    induction qs with
    | nil => exact le_rfl
    | cons q qs ih =>
      rw [show replyTime (q::qs) = replyFee q+replyTime qs from rfl,
        show replyTop (q::qs) = alignTop q [] ++ replyTop qs from rfl,
        show replyDen (q::qs) = protect (alignDen q) [] ++ replyDen qs from rfl,
        List.length_append,List.length_append,
        show limitWork (q::qs) = limitFee q+2+limitWork qs from rfl]
      have := reply_rate q
      omega
  rw [replyWork,List.length_append,List.length_singleton]
  omega

#print axioms reply_rate
#print axioms reply_work
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
