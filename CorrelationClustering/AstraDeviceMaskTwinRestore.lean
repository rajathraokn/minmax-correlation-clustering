import CorrelationClustering.AstraDeviceMaskTwinCopy

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_twin_expand (X : Tape) : ∀ Y t s1 s2 s4 : Tape,
    drive maskTwin (5 * X.length + 1)
      (MaskTwinPC.ex2, s1, twinQuad Y s2, twinTag X (false :: t), s4) =
    some (MaskTwinPC.fn1, s1, false :: twinQuad (X.reverse ++ Y) s2, t, s4) := by
  induction X with
  | nil => intro Y t s1 s2 s4; rfl
  | cons b X ih =>
    intro Y t s1 s2 s4
    have h : drive maskTwin 5
        (MaskTwinPC.ex2, s1, twinQuad Y s2, twinTag (b :: X) (false :: t), s4) =
        some (MaskTwinPC.ex2, s1, twinQuad (b :: Y) s2, twinTag X (false :: t), s4) := rfl
    have e : 5 * (b :: X).length + 1 = 5 + (5 * X.length + 1) := by
      simp only [List.length_cons]; omega
    rw [e, drive_join maskTwin h (5 * X.length + 1), ih (b :: Y) t s1 s2 s4]
    all_goals simp

#print axioms mask_twin_expand
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_twin_restore (X : Tape) : ∀ Y t s1 s2 s3 : Tape,
    drive maskTwin (3 * X.length + 1)
      (MaskTwinPC.rs1, s1, twinTag Y s2, s3, twinTag X (false :: t)) =
    some (MaskTwinPC.halt, s1, false :: twinTag (X.reverse ++ Y) s2, s3, t) := by
  induction X with
  | nil => intro Y t s1 s2 s3; rfl
  | cons b X ih =>
    intro Y t s1 s2 s3
    have h : drive maskTwin 3
        (MaskTwinPC.rs1, s1, twinTag Y s2, s3, twinTag (b :: X) (false :: t)) =
        some (MaskTwinPC.rs1, s1, twinTag (b :: Y) s2, s3, twinTag X (false :: t)) := rfl
    have e : 3 * (b :: X).length + 1 = 3 + (3 * X.length + 1) := by
      simp only [List.length_cons]; omega
    rw [e, drive_join maskTwin h (3 * X.length + 1), ih (b :: Y) t s1 s2 s3]
    all_goals simp

#print axioms mask_twin_restore
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
