import CorrelationClustering.AstraDeviceGridRuns
import CorrelationClustering.AstraDeviceInputSize

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem edit_space (op : Edit) (t : Tape) : (edit op t).length ≤ t.length + 1 := by
  cases op <;> simp [edit]
  omega

#print axioms edit_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem step_space {p : Table Q} {a b : Config Q} (h : step p a = some b) :
    tapeSize b ≤ tapeSize a + 4 := by
  obtain ⟨q,x,y,u,v⟩ := a
  unfold step at h
  cases e : p q (x.head?,y.head?,u.head?,v.head?) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨r,i,j,k,l⟩ := z
    simp [e] at h
    subst b
    simp only [tapeSize]
    have a1 := edit_space i x
    have a2 := edit_space j y
    have a3 := edit_space k u
    have a4 := edit_space l v
    omega

#print axioms step_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem drive_space {p : Table Q} {a b : Config Q} {k : ℕ} (h : drive p k a = some b) :
    tapeSize b ≤ tapeSize a + 4*k := by
  induction k generalizing a with
  | zero => simp [drive] at h; simp [h]
  | succ k ih =>
    rw [drive] at h
    cases e : step p a with
    | none => simp [e] at h
    | some c =>
      simp only [e,Option.some_bind] at h
      have g := ih h
      have u := step_space e
      omega

#print axioms drive_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem entry_size (p : GridPass n) (U : Finset (Fin n)) (c : Fin n) :
    let t := rowInput id none p.1.val.rows []
    tapeSize (entryStart c t p.2 U) ≤ 9*(n+2)^2 := by
  intro t
  have len : p.1.val.rows.length = n := p.1.property.trans List.length_finRange
  have hw : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [tapeSize,entryStart,liftCfg,boxed,zip4,rawStart,protect_length,
    t,rowInput,List.length_append,wire_length,len,wireSize,List.length_nil,Nat.add_zero,
    unary,List.length_replicate,wordBits,field_length,packedMask,List.length_map,List.length_finRange]
  nlinarith [Nat.mul_le_mul_left n hw,Nat.zero_le (n^2)]

#print axioms entry_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Total bits on all four stacks at every reachable prefix within
the entry controller's time limit, including the saved second input. -/
theorem entry_space (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    (k : ℕ) (hk : k ≤ 400*(n+2)^3) (b : Config BranchPC)
    (h : drive branchClass k (entryStart c (rowInput id none p.1.val.rows []) p.2 U) = some b) :
    tapeSize b ≤ 1609*(n+2)^3 := by
  apply (drive_space h).trans
  have he := entry_size p U c
  have le : (n+2)^2 ≤ (n+2)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  dsimp only at he
  omega

#print axioms entry_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
