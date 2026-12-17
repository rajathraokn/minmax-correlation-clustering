import CorrelationClustering.AstraDeviceMaskTwin

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_twin_chain {c d e : Config MaskTwinPC} {i j : Nat}
    (h1 : drive maskTwin i c = some d) (h2 : drive maskTwin j d = some e) :
    drive maskTwin (i + j) c = some e := by
  exact (drive_join maskTwin h1 j).trans h2

#print axioms mask_twin_chain
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_twin_cast {c d : Config MaskTwinPC} {i j : Nat}
    (h : drive maskTwin i c = some d) (e : i = j) : drive maskTwin j c = some d := by
  subst e; exact h

#print axioms mask_twin_cast
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_twin_copy (X : Tape) : ∀ Y t s1 s3 s4 : Tape,
    drive maskTwin (3 * X.length + 1)
      (MaskTwinPC.cp1, twinTag Y s1, twinTag X (false :: t), s3, twinTag Y s4) =
    some (MaskTwinPC.rv0, twinTag (X.reverse ++ Y) s1, t, s3, twinTag (X.reverse ++ Y) s4) := by
  induction X with
  | nil => intro Y t s1 s3 s4; rfl
  | cons b X ih =>
    intro Y t s1 s3 s4
    have h : drive maskTwin 3
        (MaskTwinPC.cp1, twinTag Y s1, twinTag (b :: X) (false :: t), s3, twinTag Y s4) =
        some (MaskTwinPC.cp1, twinTag (b :: Y) s1, twinTag X (false :: t), s3,
          twinTag (b :: Y) s4) := rfl
    have e : 3 * (b :: X).length + 1 = 3 + (3 * X.length + 1) := by
      simp only [List.length_cons]; omega
    rw [e, drive_join maskTwin h (3 * X.length + 1), ih (b :: Y) t s1 s3 s4]
    all_goals simp

#print axioms mask_twin_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_twin_rev (X : Tape) : ∀ Y t s2 s3 s4 : Tape,
    drive maskTwin (3 * X.length + 1)
      (MaskTwinPC.rv1, twinTag X (false :: t), s2, twinTag Y s3, s4) =
    some (MaskTwinPC.ex0, t, s2, twinTag (X.reverse ++ Y) s3, s4) := by
  induction X with
  | nil => intro Y t s2 s3 s4; rfl
  | cons b X ih =>
    intro Y t s2 s3 s4
    have h : drive maskTwin 3
        (MaskTwinPC.rv1, twinTag (b :: X) (false :: t), s2, twinTag Y s3, s4) =
        some (MaskTwinPC.rv1, twinTag X (false :: t), s2, twinTag (b :: Y) s3, s4) := rfl
    have e : 3 * (b :: X).length + 1 = 3 + (3 * X.length + 1) := by
      simp only [List.length_cons]; omega
    rw [e, drive_join maskTwin h (3 * X.length + 1), ih (b :: Y) t s2 s3 s4]
    all_goals simp

#print axioms mask_twin_rev
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
