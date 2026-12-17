import CorrelationClustering.AstraDeviceWord

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

/-- Executable bounded evaluation. A run that needs another transition
after the fuel runs out returns none. The halting test is a table lookup. -/
def runFor (p : Table Q) : ℕ → Config Q → Option (Config Q)
  | 0, c => if (step p c).isNone then some c else none
  | k+1, c =>
    match step p c with
    | none => some c
    | some d => runFor p k d

theorem runFor_iff (p : Table Q) (fuel : ℕ) (c d : Config Q) :
    runFor p fuel c = some d ↔ ∃ k ≤ fuel, Stops p c d k := by
  induction fuel generalizing c with
  | zero =>
    simp only [runFor,Nat.le_zero,exists_eq_left,Stops,drive,Option.some.injEq]
    cases h : step p c with
    | none => simp [h]; rintro rfl; exact h
    | some a => simp [h]; rintro rfl; simp [h]
  | succ fuel ih =>
    rw [runFor]
    cases h : step p c with
    | none =>
      constructor
      · intro e
        have eq : c = d := Option.some.inj e
        subst d
        exact ⟨0,Nat.zero_le _,rfl,h⟩
      · rintro ⟨_|k,_,u⟩
        · exact u.1
        · have := u.1; simp [drive,h] at this
    | some a =>
      change runFor p fuel a = some d ↔ _
      rw [ih]
      constructor
      · rintro ⟨k,b,u⟩
        refine ⟨k+1,Nat.succ_le_succ b,?_,u.2⟩
        simpa [drive,h] using u.1
      · rintro ⟨_|k,b,u⟩
        · have eq : c = d := Option.some.inj u.1
          subst d
          have := u.2
          simp [h] at this
        · exact ⟨k,Nat.le_of_succ_le_succ b,by simpa [drive,h] using u.1,u.2⟩

#print axioms runFor_iff
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ} {A : Type}

theorem runFor_label (src : LabelSource n A) (code : A → Option (Fin n)) (x : Fin n)
    (len : src.rows.length ≤ n) (s : Tape) :
    let t := rowInput code (src.fallback x) src.rows s
    runFor getWord (5*(n+2)^2) (.inl .find,wordBits (some x),t,[],[]) =
      some (.inr (),[],t,wordBits (code (sourceValue src x)),[]) := by
  intro t
  rw [runFor_iff]
  obtain ⟨k,b,h⟩ := getWord_stops src code x len s
  rw [(wireLabel_spec src code len x).1] at h
  exact ⟨k,b,h⟩

#print axioms runFor_label
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
