import CorrelationClustering.AstraDeviceRow
import CorrelationClustering.AstraWireLabel

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

def wordBits (a : Option (Fin n)) := Bits.field (labelWidth n) (labelCode a)

theorem wordBits_eq (x y : Fin n) :
    wordBits (some x) = wordBits (some y) ↔ x = y := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  have eq := (field_prefix (labelWidth n) _ _ (code_lt (some x)) (code_lt (some y))
    [] [] (by simpa [wordBits] using h)).1
  apply Fin.ext
  simpa [labelCode] using eq

#print axioms wordBits_eq
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ} {A : Type}

/-- Append the encoded miss value after the false terminator. -/
def rowInput (code : A → Option (Fin n)) (a : A) (rows : List (Fin n × A × ℕ)) (s : Tape) :=
  framed (wireRow code) rows ++ (wordBits (code a) ++ s)

theorem read_rows (code : A → Option (Fin n)) (a : A) (x : Fin n)
    (rows : List (Fin n × A × ℕ)) (s v : Tape) :
    let t := rowInput code a rows s
    let out := wordBits (code (fetch (a,0) x rows).1)
    ∃ k ≤ (rows.length+1)*(4*labelWidth n+4) + v.length + 1,
      Stops readRow (.find,wordBits (some x),t,[],v)
        (.done,out.reverse,v.reverse ++ t,[],[]) k := by
  have len (b : Option (Fin n)) : (wordBits b).length = labelWidth n := field_length _ _
  induction rows generalizing v with
  | nil =>
    have h := read_default (wordBits (some x)) (wordBits (code a)) s v (by rw [len,len])
    refine ⟨_,?_,h⟩
    simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil,len]
    omega
  | cons p rows ih =>
    obtain ⟨i,b,c⟩ := p
    let t := rowInput code a rows s
    let u := wordBits (some x)
    let y := wordBits (some i)
    let z := wordBits (code b)
    let back := z.reverse ++ (y.reverse ++ (true::v))
    let full := rowInput code a ((i,b,c)::rows) s
    have front : full = true::(y ++ (z ++ t)) := by
      simp [full,rowInput,framed,wireRow,t,y,z,wordBits]
    have rev : back.reverse ++ t = v.reverse ++ full := by simp [back,front]
    have count : back.length = 2*labelWidth n+1+v.length := by
      simp only [back,z,y,List.length_append,List.length_reverse,List.length_cons,len]
      omega
    have h := read_one u y z t v ((len _).trans (len _).symm) ((len _).trans (len _).symm)
    have matchKey : y = u ↔ i = x := wordBits_eq i x
    dsimp only at h
    simp only [← front,matchKey] at h
    by_cases hit : i = x
    · rw [if_pos hit] at h
      have g := stops_after h (read_back z.reverse t back)
      simp only [rev] at g
      refine ⟨2*u.length+3+(back.length+1),?_,?_⟩
      · simp only [u,len,List.length_cons,Nat.succ_mul]
        have := Nat.zero_le (rows.length*(4*labelWidth n+4))
        omega
      · simpa [fetch,hit,full,u,z] using g
    · rw [if_neg hit] at h
      obtain ⟨j,f,g⟩ := ih back
      have r := stops_after h g
      change Stops readRow _ (ReadPhase.done,_,back.reverse ++ t,[],[]) _ at r
      rw [rev] at r
      refine ⟨2*u.length+3+j,?_,?_⟩
      · rw [List.length_cons,Nat.succ_mul (rows.length+1)]
        rw [show u.length = labelWidth n from len _]
        omega
      · simpa only [fetch,hit,Ne.symm hit,if_false,full,u] using r

#print axioms read_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ} {A : Type}

/-- The machine needs the row bits and the encoded fallback for this query.
No label function or list lookup is available to its controller. -/
theorem wire_execution (src : LabelSource n A) (code : A → Option (Fin n)) (x : Fin n)
    (len : src.rows.length ≤ n) (s : Tape) :
    let t := rowInput code (src.fallback x) src.rows s
    let out := wordBits (wireLabel src code x).1
    ∃ k ≤ (n+1)*(4*labelWidth n+4)+1,
      Stops readRow (.find,wordBits (some x),t,[],[]) (.done,out.reverse,t,[],[]) k := by
  intro t out
  obtain ⟨k,b,h⟩ := read_rows code (src.fallback x) x src.rows s []
  refine ⟨k,b.trans ?_,?_⟩
  · simp only [List.length_nil,Nat.add_zero]
    gcongr
  · unfold out
    rw [(wireLabel_spec src code len x).1]
    exact h

#print axioms wire_execution
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
