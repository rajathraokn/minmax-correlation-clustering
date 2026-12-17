import CorrelationClustering.AstraZBranchTable

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem zRow_bits (get : Fin n → Fin n → ℚ × ℕ) (a b : Fin n) (xs : List (Fin n)) :
    let z := zRow get a b xs
    let t := zRow (withBits get) a b xs
    t.1 = z.1 ∧ t.2 ≤ z.2 + z.1.2 := by
  induction xs with
  | nil => simp [zRow]
  | cons j js ih =>
    have pay : payloadBits (get a j).1 + payloadBits (get b j).1 ≤
        (Mix.same (get a j).1 (get b j).1).2 :=
      (crossPayload _ _ _).trans (Nat.le_add_right _ _)
    have e := ih.1
    have h := ih.2
    simp only [zRow,withBits,readBits] at e h ⊢
    split <;> simp only [e] <;> exact ⟨trivial,by omega⟩

#print axioms zRow_bits
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem zFirst_bits (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (b : Fin n) (ls : List (Fin n)) :
    let z := zFirst xs get b ls
    let t := zFirst xs (withBits get) b ls
    t.1 = z.1 ∧ t.2 ≤ z.2 + z.1.2 := by
  induction ls with
  | nil => simp [zFirst]
  | cons a rest ih =>
    obtain ⟨e,h⟩ := zRow_bits get a b xs
    simp only [zFirst,e,ih.1]
    split <;> simp only [ih.1] <;> exact ⟨trivial,by omega⟩

#print axioms zFirst_bits
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def zPaid (xs : List (Fin n)) (read : Query (Fin n)) : LabelSource n (Fin n) × ℕ :=
  let get := withBits (meterMatrix xs read).1
  let rows := xs.map fun b => (b,zFirst xs get b xs)
  (⟨rows.map (fun p => (p.1,p.2.1)),id⟩,(rows.map (fun p => p.2.2)).sum)

theorem zPaid_spec (xs : List (Fin n)) (read : Query (Fin n)) :
    (zPaid xs read).1 = (sourceZero xs read).1 ∧
    (zPaid xs read).2 ≤ zCap n xs.length + (Mix.zero xs read).2 := by
  obtain ⟨eq,b⟩ := zTable_spec xs read
  let get := (meterMatrix xs read).1
  have t := fun i => zFirst_bits xs get i xs
  have fee : (zPaid xs read).2 ≤ (zTable xs read).2 +
      ((zTable xs read).1.rows.map (fun p => p.2.2)).sum := by
    simp only [zPaid,zTable,List.map_map,Function.comp_def]
    suffices ∀ ys : List (Fin n),
        (ys.map (fun i => (zFirst xs (withBits get) i xs).2)).sum ≤
        (ys.map (fun i => (zFirst xs get i xs).2)).sum +
        (ys.map (fun i => (zFirst xs get i xs).1.2)).sum from this xs
    intro ys
    induction ys with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons]
      have := (t i).2
      omega
  dsimp only [get] at t
  refine ⟨?_,?_⟩
  · rw [← eq]
    simp only [zPaid,zTable,List.map_map,Function.comp_def,fun i => (t i).1]
  · rw [eq] at fee
    exact fee.trans (Nat.add_le_add b (Nat.le_add_left _ _))

#print axioms zPaid_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
