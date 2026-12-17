import CorrelationClustering.AstraDeviceWire
import CorrelationClustering.AstraDeviceSeq

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Move a word from stack one to stack three, reversing its orientation. -/
def flipWord : Table Unit
  | _, (some b,_,_,_) => some ((),.pop,.stay,.push b,.stay)
  | _, _ => none

theorem flip_stops (x y u v : Tape) :
    Stops flipWord ((),x,y,u,v) ((),[],y,x.reverse ++ u,v) x.length := by
  refine ⟨?_,rfl⟩
  induction x generalizing u with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons,drive]
    change drive flipWord x.length ((),x,y,a::u,v) = _
    rw [ih]
    simp

#print axioms flip_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ} {A : Type}

def getWord := seqTable readRow flipWord (fun _ => ())

/-- The third stack now holds the ordinary low-bit-first field. The
jump and the change in orientation are included in the running time. -/
theorem getWord_stops (src : LabelSource n A) (code : A → Option (Fin n)) (x : Fin n)
    (len : src.rows.length ≤ n) (s : Tape) :
    let t := rowInput code (src.fallback x) src.rows s
    let out := wordBits (wireLabel src code x).1
    ∃ k ≤ 5*(n+2)^2,
      Stops getWord (.inl .find,wordBits (some x),t,[],[]) (.inr (),[],t,out,[]) k := by
  intro t out
  obtain ⟨k,b,h⟩ := wire_execution src code x len s
  have g := seq_stops (fun _ => ()) h (flip_stops out.reverse t [] [])
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  refine ⟨_,?_,g⟩
  rw [show out.length = labelWidth n from field_length _ _]
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  apply le_trans (b := (n+1)*(4*(n+1)+4)+2+(n+1))
  · have m := Nat.mul_le_mul_left (n+1) (show 4*labelWidth n+4 ≤ 4*(n+1)+4 by omega)
    omega
  · nlinarith

#print axioms getWord_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ} {A : Type}

/-- An observable execution with a quadratic step bound under the row
length invariant. Reading the resulting field returns the source label. -/
theorem getWord_correct (src : LabelSource n A) (code : A → Option (Fin n)) (x : Fin n)
    (len : src.rows.length ≤ n) (s : Tape) :
    let t := rowInput code (src.fallback x) src.rows s
    ∃ k ≤ 5*(n+2)^2, ∃ out : Tape,
      Stops getWord (.inl .find,wordBits (some x),t,[],[]) (.inr (),[],t,out,[]) k ∧
      Read.word (labelWidth n) out = some (labelCode (code (sourceValue src x)),[]) := by
  intro t
  obtain ⟨k,b,h⟩ := getWord_stops src code x len s
  refine ⟨k,b,_,h,?_⟩
  rw [(wireLabel_spec src code len x).1]
  simpa [wordBits] using Read.word_eq _ _ [] (code_lt (code (sourceValue src x)))

#print axioms getWord_correct
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
