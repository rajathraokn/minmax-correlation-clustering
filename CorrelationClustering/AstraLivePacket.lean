import CorrelationClustering.AstraLiveSolver

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V]

structure Dimensions (xs : List V) (r : ℕ) (rs : List (Row V)) (H : ℕ) : Prop where
  big : 4096 ≤ H
  nodes : xs.length ≤ H
  rows : Fintype.card (Bool × Ids rs) ≤ H
  cols : Fintype.card (Vars xs r) ≤ H
  coeff : height xs.length ≤ H
  count : (indices rs).length ≤ H
  size : (keys xs r).length ≤ H
  lim : Bits.steps (Ids rs) (Vars xs r) (height xs.length) ≤ H

open Rate in
theorem dimensions (xs : List V) (pos neg : V → Finset V) (r B : ℕ) :
    Dimensions xs r (rows xs pos neg B r) ((xs.length+524288)^(24*r+120)) := by
  let rs := rows xs pos neg B r
  let m := Fintype.card (Bool × Ids rs)
  let p := Fintype.card (Vars xs r)
  let M := height xs.length
  let n := xs.length
  let N := n+524288
  let k := 4*r+17
  let H := N^(6*k+18)
  have big : 4096 ≤ N := by unfold N; omega
  have two : 2 ≤ N := by omega
  have one : 1 ≤ N^0 := by simp
  have base : n ≤ N^1 := small (by unfold N; omega)
  have rowsLe : rs.length ≤ N^(4*r+16) :=
    (rows_bound xs pos neg B r).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (questions_power n r))
  have twice : 2*rs.length ≤ N^k :=
    (times (small two) rowsLe).trans (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
  have count : m ≤ N^k := by
    simp only [m,Fintype.card_prod,Fintype.card_bool,Ids,Fintype.card_coe]
    exact (Nat.mul_le_mul_left 2 (List.toFinset_card_le rs)).trans twice
  have len : (columns xs r).length ≤ N^k := by
    have lim := times (raise (plus two (raise base 2) one) r) (raise base 4)
    exact (columns_bound xs r).trans (lim.trans (Nat.pow_le_pow_right (by omega)
      (by unfold k; rw [show max (1*2 : ℕ) 0 + 1 = 3 by decide]; omega)))
  have col : p ≤ N^k := by
    simpa only [p,Vars,Fintype.card_coe] using (List.toFinset_card_le (columns xs r)).trans len
  have coeff : M ≤ N^k :=
    (times (small (show n+3 ≤ N by unfold N; omega)) (small (show n+1 ≤ N by unfold N; omega))).trans
      (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
  have posM : 1 ≤ M := by unfold M height; exact Nat.mul_pos (by omega) (by omega)
  have lim := (Cut.fuel_bound _ _ _ posM).trans (Cut.fuel_power big count col coeff)
  have grow : N^k ≤ H := Nat.pow_le_pow_right (by omega) (by omega)

  have grow0 : N ≤ H := (small (le_refl N)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h : H = (xs.length+524288)^(24*r+120) := by
    unfold H N k n
    rw [show 6*(4*r+17)+18 = 24*r+120 by ring]
  rw [← h]
  refine ⟨big.trans grow0,(show n ≤ N by unfold N; omega).trans grow0,count.trans grow,
    col.trans grow,coeff.trans grow,?_,?_,lim⟩
  · rw [indices_size]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (twice.trans grow)
  · simpa only [keys,List.length_map,List.length_attach] using len.trans grow

open Bits.Code in
def heightCode (n : ℕ) := (lit n + lit 3) * (lit n + lit 1)

def livePacket (xs : List V) (r : ℕ) (rs : List (Row V)) : Packet xs r × ℕ :=
  let ks := keys xs r
  let is := indices rs
  let A := dense xs r rs
  let b := right rs
  let h := (heightCode xs.length).run
  let z := Bits.liveMeter (Bits.keyTest xs r) ks A b h.1 is
  let out := Bits.liveRecover (Bits.keyTest xs r) ks is h.1 (mask A z.1) (rhs b z.1)
  (packPoint xs r out.1,z.2+out.2+h.2)

theorem livePacket_spec (xs : List V) (all : ∀ j, j ∈ xs) (r : ℕ) (rs : List (Row V)) {H : ℕ}
    (cap : Dimensions xs r rs H) (sm : Small xs.length r rs) (wide : PivotWidths xs r rs) :
    (livePacket xs r rs).1 = (scalarPacket xs r rs).1 ∧
    (livePacket xs r rs).2 ≤ (scalarPacket xs r rs).2 + H^185 := by
  have high := cap.big
  have two : 2 ≤ H := by omega
  have n := Bits.Code.leaf two cap.nodes
  have h : Bits.Code.Fits H (heightCode xs.length) 6 :=
    (n.add (Bits.Code.leaf two (by omega : 3 ≤ H))).mul (n.add (Bits.Code.leaf two (by omega : 1 ≤ H)))
  have ht : (heightCode xs.length).run.1 = height xs.length := h.cost.1
  let ks := keys xs r
  let is := indices rs
  let A := dense xs r rs
  let b := right rs
  let M := height xs.length
  have pos : 1 ≤ M := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have size : Fintype.card (Ids rs) ≤ H := by
    have d := cap.rows
    rw [Fintype.card_prod,Fintype.card_bool] at d
    omega
  have rb (i : Ids rs) : |right rs i| ≤ height xs.length := by
    have le := (sm i.1 (List.mem_toFinset.mp i.2)).2.1
    rw [← Int.natCast_natAbs]
    exact_mod_cast le.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < xs.length+3))
  obtain ⟨same,le⟩ := Bits.liveMeter_spec (Bits.keyTest_spec all r) ks A b M is high cap.rows cap.cols cap.coeff pos cap.lim
    cap.count cap.size (keys_all xs r) (dense_bound xs rs sm) rb (fun s => (wide s).1)
  let s := (Bits.meter (Bits.wordQuestion ks A b M is) is ∅).1
  obtain ⟨eq,bound⟩ := Bits.liveRecover_spec (Bits.keyTest_spec all r) ks (keys_all xs r) is M (mask A s) (rhs b s) two size cap.cols cap.coeff
  have cost := Rate.plus two (Rate.plus two (le_refl (H^183)) (le_refl (H^40))) h.cost.2
  change H^183 + H^40 + (heightCode xs.length).run.2 ≤ H^185 at cost
  simp only [livePacket,scalarPacket,ht]
  unfold s at eq bound
  unfold ks is A b M at same le eq bound
  rw [same,eq]
  exact ⟨rfl,by omega⟩

#print axioms dimensions
#print axioms livePacket_spec
end CorrelationClustering.Astra.Exec
