import CorrelationClustering.AstraDecodeState

namespace CorrelationClustering.Astra.Exec.Bits
open LP Matrix
variable {κ : Type*} [DecidableEq κ] [Fintype κ] {xs : List κ}
variable {cmp : κ → κ → Bool × ℕ} {priceKey : ℕ}

def decodeFee (l p M i : ℕ) :=
  l*scalarFee (Cut.dirBits p M i) + scalarFee (Cut.dotBits p M i+1) +
    (l^2+l)*scalarFee (19*(moveBits p M i+1))

theorem decodeMove_cost (ok : KeyCost cmp priceKey) (all : ∀ j, j ∈ xs) (M i : ℕ) (S : Cut.State κ) (a : Cut.Vec κ) (r : ℕ)
    (state : Elim.StateWidth M i S) (cut : Elim.CutWidth xs M i S a)
    (ha : ∀ j, Width M (a j)) :
    let p := Fintype.card κ
    (decodeMove cmp xs ⟨r,Cut.dirBits p M i,Cut.dotBits p M i,moveBits p M i⟩
      (Cut.step p) S a).2 ≤ decodeFee xs.length p M i := by
  let p := Fintype.card κ
  let v := (vector xs (Cut.dirBits p M i) S.P a).1
  have h : Elim.Systems xs (Cut.dirBits p M i) S.P a := cut.1
  have eq : v = (Elim.direction xs S.P a).1 := by unfold v; rw [vector_eq all h]
  have hv : ∀ j, Width (Cut.dirBits p M i) (v j) := by rw [eq]; exact cut.2.1
  have dir := decodeVector_cost ok all _ _ _ h cut.2.1
  obtain ⟨dot,small,_⟩ := dot_spec all a v ha hv (le_refl (Cut.dotBits p M i))
  have sw : Width (Cut.dotBits p M i) (a ⬝ᵥ v) := small
  have f := (rescale_spec sw).1
  have sc := decode_cost sw.scale
  have cells := decodeState_cost xs (moveBits p M i) S a v (Cut.step p) (Cut.factor (a ⬝ᵥ v))
    (by unfold moveBits; omega)
    (fun j k => (state.2 j k).mono (by unfold p moveBits; omega))
    (fun j => (state.1 j).mono (by unfold p moveBits; omega))
    (fun j => (ha j).mono (by unfold moveBits; omega))
    (fun j => (hv j).mono (by unfold moveBits; omega))
    ((Width.step p).mono (by unfold moveBits; omega))
    (sw.scale.mono (by unfold moveBits; omega))
  have read (x : ℚ) : (decode (word x)).1 = x := (decode_eq _).trans (Rat.num_divInt_den x)
  unfold v p at dot f cells sc
  simp only [decodeMove,decodeVector_eq ok all,dot,f,read,decodeFee]
  exact Nat.add_le_add (Nat.add_le_add dir sc) cells

open Rate in
theorem decode_power {l p M i H : ℕ} (big : 512 ≤ H) (hl : l ≤ H)
    (hp : p ≤ H) (hc : M ≤ H) (hi : i ≤ H) :
    decodeFee l p M i ≤ H^140 := by
  have two : 2 ≤ H := by omega
  have one : 1 ≤ H^0 := by simp
  have few (x : ℕ) (h : x ≤ 512) : x ≤ H^1 := small (h.trans big)
  have succ := Rate.plus two (small hp) one
  have width := solverBits_le (by omega : 128 ≤ H) hl hp hc hi
  unfold solverBits at width
  have center : Cut.centerBits p M i ≤ H^30 := by omega
  have input : Cut.inputBits p M i ≤ H^30 := by omega
  have dir : Cut.dirBits p M i ≤ H^30 := by omega
  have dot : Cut.dotBits p M i ≤ H^30 := by omega
  have low := Rate.plus two (Rate.plus two (small two) (small hc)) (Rate.times (few 128 (by decide)) succ)
  have move := Rate.plus two (Rate.plus two (Rate.plus two (Rate.plus two low input) center) dir)
    (Rate.plus two dot one)
  have scalar {x k : ℕ} (hx : x ≤ H^k) : scalarFee x ≤ H^(1+(max k 0+1)*3) :=
    Rate.times (small big) (raise (Rate.plus two hx one) 3)
  have cost := scalar (Rate.times (few 19 (by decide)) (Rate.plus two move one))
  have cells := Rate.times (Rate.plus two (raise (small hl) 2) (small hl)) cost
  have out := Rate.plus two (Rate.plus two (Rate.times (small hl) (scalar dir))
    (scalar (Rate.plus two dot one))) cells
  exact out.trans (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms decodeMove_cost
#print axioms decode_power
end CorrelationClustering.Astra.Exec.Bits
