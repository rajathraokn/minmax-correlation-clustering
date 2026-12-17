import CorrelationClustering.AstraCursorWalk

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def wireCap (n : ℕ) := wireSize n n + n*(n*wireStep n+1+2*wireSize n n)

theorem wireCap_le (n : ℕ) : wireCap n ≤ (n+2)^8 := by
  have a : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have b : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold wireCap wireSize wireStep vertexFee
  calc
    _ ≤ n*(2*(n+1)+1)+1+n*(n*(1+2*(n+1)+(n+n+3))+1+2*(n*(2*(n+1)+1)+1)) := by gcongr
    _ ≤ _ := by ring_nf; omega

#print axioms wireCap_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Write one retained table. Charge the scan and both cursor moves per idle request. -/
def wireStore {A : Type} (s : LabelSource n A) (code : A → Option (Fin n)) (h : Tape) :=
  let t := wireWrite code s.rows []
  let read := fun x => cursorTurn (code (s.fallback x)) x n t.1
  let lab := fun x => (read x).1
  let b := labelWidth n
  let step := Words.compile (w := (n*b).size) 0 b (storeLabels lab)
  (lab,t.2+simControl step (fetchFee (fun i => (read i).2.1)) (n*b) (.idle (List.finRange n)) h)

theorem wireStore_spec {A : Type} (s : LabelSource n A) (code : A → Option (Fin n))
    (h : Tape) (hs : s.rows.length ≤ n) :
    (wireStore s code h).1 = (fun i => code (sourceValue s i)) ∧
    (wireStore s code h).2 ≤ wireCap n := by
  have read := fun i => cursorTurn_spec code (s.fallback i) i s.rows n hs
  simp only [wireStore,wireWrite_eq]
  refine ⟨funext (fun i => (read i).1),?_⟩
  rw [fetch_control _ _ _ _ (labelWidth_pos n) (n*labelWidth n) (.idle (List.finRange n)) h (List.finRange n)
    ⟨rfl,by rw [List.length_finRange]⟩]
  unfold wireCap
  apply Nat.add_le_add
  · unfold wireSize
    gcongr
  · apply le_trans (Words.sum_le_length _ _ (n*wireStep n+1+2*wireSize n n) ?_)
    · rw [List.length_finRange]
    · intro i _
      apply (read i).2.2.trans
      unfold wireSize
      gcongr

#print axioms wireStore_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
