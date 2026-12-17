import CorrelationClustering.AstraDeviceResidueLoop

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem residue_digits (xs : Tape) :
    Bits.field xs.length (residueValue xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons,residueValue,Bits.field,
      show (b.toNat+2*residueValue xs)/2 = residueValue xs by cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega,ih]
    congr 1
    cases b <;> simp

theorem residue_columns (xs : Columns) :
    residueValue (xs.map Prod.snd) = columnValue Prod.snd xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.map_cons,residueValue,columnValue,ih]

theorem residue_zip (w x y : ℕ) :
    (Bits.field w x).zip (Bits.field w y) = pairColumns w x y := by
  induction w generalizing x y with
  | zero => rfl
  | succ w ih => rw [Bits.field,Bits.field,List.zip_cons_cons,pairColumns,ih]

def radiusBase (q : RadiusQuery) := pairColumns (radiusWidth q) q.1.den 0

def fromResidue (c : Bool) (xs : Columns) (u : Tape) :=
  u.zip (flipCarry c (xs.map Prod.snd))

theorem radius_base (q : RadiusQuery) :
    (radiusBase q).length = radiusWidth q ∧
    columnValue Prod.fst (radiusBase q) = q.1.den ∧
    columnValue Prod.snd (radiusBase q) = 0 := by
  apply ratio_columns
  · exact Nat.size_le.mp (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
  · positivity

theorem residue_limit (q : RadiusQuery) :
    let ys := repeatBorrow (radiusBase q) q.2.natAbs
    fromResidue (!radiusSign q) ys (Bits.field (radiusWidth q) q.1.num.natAbs) =
      radiusColumns q := by
  intro ys
  let p := q.2.natAbs*q.1.den
  let bits := ys.map Prod.snd
  obtain ⟨len,first,zero⟩ := radius_base q
  have size : bits.length = radiusWidth q := by
    rw [show bits = ys.map Prod.snd from rfl,List.length_map,(repeat_width _ _).1,len]
  have bound : p < 2^radiusWidth q := by
    rw [radiusWidth,pow_add,Nat.mul_comm (2^digits q.1)]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp (le_refl _))
      (Nat.size_le.mp (le_max_right _ _))
  have g := repeat_residue (radiusBase q) q.2.natAbs zero (by rw [first,len]; exact bound)
  rw [first,len] at g
  have pos : radiusSign q = true → 0 < p := by
    intro h
    have neg := of_decide_eq_true h
    exact Nat.mul_pos (by omega) q.1.den_pos
  have val : residueValue (flipCarry (!radiusSign q) bits) = radiusLimit q :=
    residue_recover bits p (radiusSign q) (size.symm ▸ bound)
      (by rw [size]; unfold bits; rw [residue_columns]; exact g) pos
  have l (bs : Tape) (c : Bool) : (flipCarry c bs).length = bs.length := by
    induction bs generalizing c with
    | nil => rfl
    | cons b bs ih => rw [flipCarry,List.length_cons,ih,List.length_cons]
  have e := residue_digits (flipCarry (!radiusSign q) bits)
  rw [l,size,val] at e
  unfold fromResidue radiusColumns
  rw [← residue_zip]
  exact congrArg (List.zip (Bits.field (radiusWidth q) q.1.num.natAbs)) e.symm

#print axioms residue_digits
#print axioms residue_columns
#print axioms residue_zip
#print axioms radius_base
#print axioms residue_limit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
