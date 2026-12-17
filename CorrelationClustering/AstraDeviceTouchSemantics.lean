import CorrelationClustering.AstraDeviceTouchBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem touch_word_inj : Function.Injective (wordBits (n := n)) := by
  intro x y h
  have eq := (field_prefix (labelWidth n) _ _ (code_lt x) (code_lt y)
    [] [] (by simpa [wordBits] using h)).1
  simpa only [decode_code] using congrArg (labelDecode n) eq

#print axioms touch_word_inj
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def touchCode : Option (Fin n) ⊕ Fin n → Tape
  | .inl a => false::(wordBits a).reverse
  | .inr a => true::(wordBits (some a)).reverse

theorem touch_code : Function.Injective (touchCode (n := n)) := by
  intro a b
  cases a <;> cases b <;> simp [touchCode,touch_word_inj.eq_iff]

#print axioms touch_code
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem touch_rep (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (xs : List (Fin n)) :
    rep xs (touchKey U hit f p) = rep xs (attach U p f (· ∈ hit.image f)) := by
  have eq : touchKey U hit f p = fun x => touchCode (attach U p f (· ∈ hit.image f) x) := by
    funext x
    have e : (maskBit U x && !maskBit (hit.image f) (f x)) = true ↔
        x ∈ U ∧ f x ∉ hit.image f := by
      rw [Bool.and_eq_true,maskBit_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,maskBit_iff]
    unfold touchKey attach
    by_cases h : x ∈ U ∧ f x ∉ hit.image f
    · rw [e.mpr h,if_pos h]; rfl
    · rw [Bool.eq_false_iff.mpr (mt e.mp h),if_neg h]; rfl
  rw [eq]
  funext x
  simp only [rep,touch_code.eq_iff]

#print axioms touch_rep
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
