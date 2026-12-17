import CorrelationClustering.AstraIndexPacket

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face

/-- The Boolean marks saturation. At the final position, a nonempty
remaining word means saturation, even if all the low bits were zero. -/
def clipWord : ℕ → ℕ → ℕ × Bool × ℕ
  | 0, x => if x = 0 then (0,false,1) else (1,true,1)
  | b+1, x =>
    let z := clipWord b (x/2)
    (2*z.1 + (if z.2.1 then 0 else x%2),z.2.1,z.2.2+3)

theorem clipWord_spec (b x : ℕ) :
    let z := clipWord b x
    z.1 = min (2^b) x ∧ z.2.1 = decide (2^b ≤ x) ∧ z.2.2 = 3*b+1 := by
  induction b generalizing x with
  | zero =>
    cases x with
    | zero => decide
    | succ x => simp [clipWord]
  | succ b ih =>
    obtain ⟨eq,sat,fee⟩ := ih (x/2)
    simp only [clipWord,eq,sat,fee,pow_succ,decide_eq_true_eq]
    have h : (2^b ≤ x/2) ↔ (2^b * 2 ≤ x) := by omega
    simp only [h,eq_self_iff_true,true_and]
    split <;> omega

/-- A proof-only equality lets the caller share a computed width. -/
def clipAt (b : ℕ) {w : ℕ} (same : b = w) (x : ℕ) : Digit w :=
  ⟨(clipWord b x).1,Nat.lt_succ_of_le (by rw [(clipWord_spec b x).1,same]; exact min_le_left _ _)⟩

theorem clipAt_val {w b : ℕ} (same : b = w) (x : ℕ) :
    (clipAt b same x).val = min (2^w) x := by
  change (clipWord b x).1 = _
  rw [(clipWord_spec b x).1,same]

variable {V : Type*} [DecidableEq V]

def directPacket (xs : List V) (r b : ℕ) (same : b = bitBound xs.length r)
    (out : ℕ × (Vars xs r → ℕ)) : Packet xs r :=
  (clipAt b same (max 1 out.1),
    ⟨(keys xs r).map (fun j => clipAt b same (out.2 j)),by simp [keys]⟩)

theorem directPacket_eq (xs : List V) (r b : ℕ) (same : b = bitBound xs.length r)
    (out : ℕ × (Vars xs r → ℕ)) :
    directPacket xs r b same out = packPoint xs r out := by
  apply Prod.ext
  · exact Fin.ext (clipAt_val same _)
  apply Subtype.ext
  simp only [directPacket,keys,List.map_map,Function.comp_def,packPoint,encode]
  conv_rhs => rw [← List.attach_map_val]
  apply List.map_congr_left
  intro j _
  apply Fin.ext
  simp only [Function.comp_def,clipAt_val,dif_pos (List.mem_toFinset.mpr j.property)]

#print axioms clipWord_spec
#print axioms directPacket_eq
end CorrelationClustering.Astra.Exec.Bits
