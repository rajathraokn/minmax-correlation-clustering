import CorrelationClustering.AstraMixPrepare

namespace CorrelationClustering.Astra.Exec.Mix
open LP Bits.Radial
variable {V : Type*} {n r : ℕ}

def same (x y : ℚ) :=
  let t := leRat x y
  (t.1.1 && !t.1.2,t.2+2)

theorem same_eq (x y : ℚ) : (same x y).1 = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [same,leRat,(cross_spec x y.num y.den y.den_pos).1,Rat.num_div_den]
  rcases lt_trichotomy x y with h|h|h
  · simp [h,h.ne]
  · simp [h]
  · simp [not_le.mpr h,h.ne']

def sameRow (d : V → V → ℚ) (a b : V) : List V → Bool × ℕ
  | [] => (true,0)
  | j :: js =>
    let t := same (d a j) (d b j)
    if t.1 then
      let z := sameRow d a b js
      (z.1,t.2+z.2)
    else (false,t.2)

variable [DecidableEq V] {w : Col V → ℚ}

theorem sameRow_spec (safe : SafeState n r r w) (a b : V) (js : List V) :
    let z := sameRow (distance w) a b js
    z.1 = decide (js.map (distance w a) = js.map (distance w b)) ∧
    z.2 ≤ js.length * unitCost (mixBits n r) := by
  induction js with
  | nil => simp [sameRow]
  | cons j js ih =>
    have pay : (same (distance w a j) (distance w b j)).2 ≤ unitCost (mixBits n r) := by
      have u : Width (mixBits n r) (distance w a j) := widen safe ([],a,j,a,j) (Nat.zero_le _)
      have v : Width (mixBits n r) (distance w b j) := widen safe ([],b,j,b,j) (Nat.zero_le _)
      apply (cell_paid _ _).trans
      have le := max_le (digits_le u) (digits_le v)
      apply le_trans (b := cmpFee (mixBits n r+1)+2)
      · simp only [cell,cmpFee,Bits.mulFee]
        gcongr
      unfold unitCost Bits.scalarFee cmpFee Bits.mulFee
      nlinarith [Nat.zero_le ((mixBits n r)^3)]
    obtain ⟨eq,le⟩ := ih
    rw [sameRow,List.length_cons,Nat.succ_mul js.length,add_comm (js.length*_)]
    simp only [same_eq,decide_eq_true_eq,List.map_cons,List.cons.injEq]
    split
    next h => exact ⟨by simp [h,eq],Nat.add_le_add pay le⟩
    next h => exact ⟨by simp [h],pay.trans (Nat.le_add_right _ _)⟩

#print axioms sameRow_spec
end CorrelationClustering.Astra.Exec.Mix
