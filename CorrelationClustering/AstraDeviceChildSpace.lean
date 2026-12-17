import CorrelationClustering.AstraDeviceChildMaskInput

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem edit_shrink (op : Edit) (t : Tape) : t.length ≤ (edit op t).length+1 := by
  cases op <;> simp [edit] <;> omega

#print axioms edit_shrink
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem step_shrink {p : Table Q} {a b : Config Q} (h : step p a = some b) :
    tapeSize a ≤ tapeSize b+4 := by
  obtain ⟨q,x,y,u,v⟩ := a
  unfold step at h
  cases e : p q (x.head?,y.head?,u.head?,v.head?) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨r,i,j,k,l⟩ := z
    simp [e] at h
    subst b
    simp only [tapeSize]
    have a1 := edit_shrink i x
    have a2 := edit_shrink j y
    have a3 := edit_shrink k u
    have a4 := edit_shrink l v
    omega

#print axioms step_shrink
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem drive_shrink {p : Table Q} {a b : Config Q} {k : ℕ} (h : drive p k a = some b) :
    tapeSize a ≤ tapeSize b+4*k := by
  induction k generalizing a with
  | zero => simp [drive] at h; simp [h]
  | succ k ih =>
    rw [drive] at h
    cases e : step p a with
    | none => simp [e] at h
    | some c =>
      simp only [e,Option.some_bind] at h
      have g := ih h
      have u := step_shrink e
      omega

#print axioms drive_shrink
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
