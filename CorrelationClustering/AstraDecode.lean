import CorrelationClustering.AstraWidthCode

namespace CorrelationClustering.Astra.Exec.Bits

def scanWidth (q : Fraction) := max q.1.natAbs.size q.2.size

def normalized (q : Fraction) := canonical (scanWidth q) q.1 q.2

theorem normalized_spec (q : Fraction) :
    (normalized q).1 = word (unpackRat q) ∧
    (normalized q).2 ≤ scanWidth q+1+reduceFee (scanWidth q) := by
  apply canonical_spec
  · exact Nat.size_le.mp (le_max_left _ _)
  · rw [Int.natAbs_natCast]
    exact Nat.size_le.mp (le_max_right _ _)

/-- The constructor takes its data from the measured normalization.
The positivity and coprimality proofs are erased. -/
def decode (q : Fraction) : ℚ × ℕ :=
  let z := normalized q
  let x : ℚ := ⟨z.1.1,z.1.2,
    by change (normalized q).1.2 ≠ 0; rw [(normalized_spec q).1]; exact (unpackRat q).den_nz,
    by change (normalized q).1.1.natAbs.Coprime (normalized q).1.2
       rw [(normalized_spec q).1]; exact (unpackRat q).reduced⟩
  (x,z.2 + scanWidth q + scanWidth q + 1)

theorem decode_eq (q : Fraction) : (decode q).1 = unpackRat q := by
  apply Rat.ext
  · exact congrArg Prod.fst (normalized_spec q).1
  · exact congrArg Prod.snd (normalized_spec q).1

theorem decode_cost {b : ℕ} {x : ℚ} (h : Width b x) :
    (decode (word x)).2 ≤ scalarFee b := by
  have a : x.num.natAbs.size ≤ b+1 := Nat.size_le.mpr (fit_word h).1
  have u := (fit_word h).2
  rw [Int.natAbs_natCast] at u
  have w : scanWidth (word x) ≤ b+1 := max_le a (Nat.size_le.mpr u)
  have pay := (normalized_spec (word x)).2
  have larger : reduceFee (scanWidth (word x)) ≤ reduceFee (b+1) := by
    unfold reduceFee passFee
    gcongr
  change (normalized (word x)).2 + scanWidth (word x) + scanWidth (word x) + 1 ≤ _
  have bound : b+1+1+reduceFee (b+1)+(b+1)+(b+1)+1 ≤ scalarFee b := by
    unfold reduceFee passFee scalarFee
    nlinarith [Nat.zero_le (b^3)]
  omega

theorem cell_decode {b : ℕ} (e : Expr) (h : e.bounded b) (le : e.size ≤ 19) :
    (decode (Expr.cell b e).1).2 ≤ scalarFee (19*(b+1)) := by
  have cap := Nat.mul_le_mul_right (b+1) le
  obtain ⟨eq,hx,_⟩ := e.compute_spec h cap
  rw [Expr.cell,eq]
  exact decode_cost (hx.mono cap)

#print axioms decode_eq
#print axioms decode_cost
#print axioms cell_decode
end CorrelationClustering.Astra.Exec.Bits
