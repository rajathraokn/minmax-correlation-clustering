import CorrelationClustering.AstraDeviceHitColumns

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sweepHits (s u : Fin n → Bool) (f : Fin n → Fin n → Bool) :
    List (Fin n) → (Fin n → Bool) → Fin n → Bool
  | [], h => h
  | x::xs, h => sweepHits s u f xs (addHits (s x && !u x) u h (f x))

theorem hit_sweep (s u : Fin n → Bool) (f : Fin n → Fin n → Bool) (rows cols : List (Fin n))
    (h : Fin n → Bool) (z : Tape) :
    Stops scanHits (.next,rows.flatMap (fun x => cols.map (f x)),bitPairs u h cols,z,rowFlags s u rows)
      (.done,[],bitPairs u (sweepHits s u f rows h) cols,z,[])
      (rows.length*(8*cols.length+4)+1) := by
  induction rows generalizing h with
  | nil => rw [List.length_nil,zero_mul]; exact ⟨rfl,rfl⟩
  | cons x rows ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _),Nat.add_assoc]
    have p := hit_line (s x && !u x) u h (f x) cols
      (rows.flatMap fun i => cols.map (f i)) z (rowFlags s u rows)
    exact stops_after p (ih _)

#print axioms hit_sweep
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem hit_sweep_iff (s u : Fin n → Bool) (f : Fin n → Fin n → Bool)
    (rows : List (Fin n)) (h : Fin n → Bool) (j : Fin n) :
    sweepHits s u f rows h j = true ↔ h j = true ∨
      (u j = true ∧ ∃ i ∈ rows, s i = true ∧ u i ≠ true ∧ f i j = true) := by
  induction rows generalizing h with
  | nil => simp [sweepHits]
  | cons x rows ih =>
    rw [sweepHits,ih,List.exists_mem_cons_iff]
    simp only [addHits,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true]
    tauto

#print axioms hit_sweep_iff
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def hitTest (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (i j : Fin n) :=
  (test (get i j).1 1 (4*u)).1.2

theorem hit_flat (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) :
    let xs := List.finRange n
    hitBits get u = xs.flatMap (fun i => xs.map (hitTest get u i)) := by
  intro xs
  suffices h : ∀ rows : List (Fin n),
      (rows.product xs).map (fun p => hitTest get u p.1 p.2) =
        rows.flatMap (fun i => xs.map (hitTest get u i)) from h xs
  intro rows
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    rw [show (i::rows).product xs = xs.map (Prod.mk i) ++ rows.product xs by rfl,
      List.map_append,List.map_map,ih,List.flatMap_cons]
    rfl

#print axioms hit_flat
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
