import CorrelationClustering.AstraWireStore

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem wireAllowance (lab : Fin n → Option (Fin n)) (x : Fin n) :
    (chargedLabel lab x).2 + wireCap n ≤ (n+2)^8 := by
  let b := labelWidth n
  let w := (n*b).size
  let st := simulate (Words.compile (w := w) 0 b (storeLabels lab)) (n*b)
    (.idle (List.finRange n)) []
  obtain ⟨_,store,read⟩ := labels_tape lab x
  have cap := Nat.add_le_add (Nat.add_le_add store read) (labels_control lab x st.1.2)
  have vs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs : wireCap n ≤ n*(2*(n+1)+1)+1+n*(n*(1+2*(n+1)+(n+n+3))+1+2*(n*(2*(n+1)+1)+1)) := by
    have hl : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold wireCap wireSize wireStep vertexFee
    gcongr
  apply (Nat.add_le_add cap hs).trans
  let total (B W : ℕ) := History.fee W (n*B) + (B*(n*B*(W+1)+B*(W+1)+W+3)+1) +
    (n*B*(B+2+wordFee W+bitFee W B) + B*(1+wordFee W+bitFee W B))
  have hb : b ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hw : w ≤ n*(n+1) := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.mul_le_mul_left n hb)
  have ht : total b w ≤ total (n+1) (n*(n+1)) := by
    unfold total History.fee wordFee bitFee
    gcongr
  apply (Nat.add_le_add ht le_rfl).trans
  unfold total History.fee wordFee bitFee
  ring_nf
  omega

#print axioms wireAllowance
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

variable {A : Type}

def wireLabel (s : LabelSource n A) (code : A → Option (Fin n)) (x : Fin n) :=
  let a := wireStore s code []
  let v := chargedLabel a.1 x
  (v.1,v.2+a.2)

theorem wireLabel_spec (s : LabelSource n A) (code : A → Option (Fin n))
    (h : s.rows.length ≤ n) (x : Fin n) :
    (wireLabel s code x).1 = code (sourceValue s x) ∧ (wireLabel s code x).2 ≤ (n+2)^8 := by
  obtain ⟨e,b⟩ := wireStore_spec s code [] h
  simp only [wireLabel,e]
  exact ⟨(chargedLabel_spec _ _).1,(Nat.add_le_add le_rfl b).trans (wireAllowance _ _)⟩

#print axioms wireLabel_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

variable {A : Type}

/-- Both the key table and the optional marks use two complete stores. -/
def wirePair (s : LabelSource n A) (f : A → Mark (Fin n)) (v : Fin n) :=
  let a := wireLabel s (fun t => (flagPair (f t)).1) v
  let b := wireLabel s (fun t => (flagPair (f t)).2) v
  (flagDecode a.1 b.1,a.2+b.2)

theorem wirePair_spec (s : LabelSource n A) (f : A → Mark (Fin n)) (v : Fin n)
    (h : s.rows.length ≤ n) :
    (wirePair s f v).1 = f (sourceValue s v) ∧ (wirePair s f v).2 ≤ pairFee n := by
  obtain ⟨a,ca⟩ := wireLabel_spec s (fun t => (flagPair (f t)).1) h v
  obtain ⟨b,cb⟩ := wireLabel_spec s (fun t => (flagPair (f t)).2) h v
  refine ⟨?_,Nat.add_le_add ca cb⟩
  simp only [wirePair,a,b,flagDecode_pair]

#print axioms wirePair_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
