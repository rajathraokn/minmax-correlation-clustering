import CorrelationClustering.AstraKeyWidth

namespace CorrelationClustering.Astra.Exec.Bits

def startWord (n r : ℕ) :=
  let l := logTwo n.size n
  let k := (Code.lit l.1 + Code.lit 1).run
  let y := (Code.lit r + Code.lit 2).run
  let d := divide y.1.size y.1 n.size l.1
  let e := (Code.lit d.1 + Code.lit 1).run
  let z := (Code.power (Code.power (Code.lit 2) e.1) 2).run
  ((k.1,z.1),n.size+l.2+k.2+y.2+y.1.size+d.2.2+e.2+z.2)

theorem startWord_spec (n r : ℕ) :
    (startWord n r).1 = (rounds n,(rootA n r)^2) ∧
    (startWord n r).2 ≤ (n+524288)^(40*r+40) := by
  let N := n+524288
  let H := N^(r+1)
  have twoN : 2 ≤ N := by unfold N; omega
  have large : n+524288 ≤ H := Nat.le_self_pow (by omega) _
  have two : 2 ≤ H := by omega
  have hr : r+2 ≤ H := by
    have e : r+1 < 2^(r+1) := Nat.lt_two_pow_self
    exact e.trans_le (Nat.pow_le_pow_left twoN _)
  have hn : n < 2^n.size := Nat.size_le.mp le_rfl
  have hl := Nat.log_le_self 2 n
  obtain ⟨eq,cost⟩ := logTwo_spec n.size n hn
  have den : (r+2) < 2^(r+2).size := Nat.size_le.mp le_rfl
  have dv := divide_spec _ _ den (by omega) n.size _ (hl.trans_lt hn)
  have one := Code.leaf two (by omega : 1 ≤ H)
  have y := ((Code.leaf two (by omega : r ≤ H)).add (Code.leaf two two)).cost
  have k := ((Code.leaf two (show Nat.log 2 n ≤ H by omega)).add one).cost
  have q := Nat.div_le_self (Nat.log 2 n) (r+2)
  have e := ((Code.leaf two (show Nat.log 2 n / (r+2) ≤ H by omega)).add one).cost
  have z := (((Code.leaf two two).pow
    (show Nat.log 2 n / (r+2) + 1 ≤ H by omega)).pow two).cost
  simp only [Code.eval_add,Code.eval_lit,Code.eval_power] at k y e z
  simp only [startWord,eq,k.1,y.1,dv,e.1,z.1,rounds,rootA,Nat.log2_eq_log_two,true_and]
  have len : n.size ≤ H := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have yl : (r+2).size ≤ H := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hr
  have ll : (logTwo n.size n).2 ≤ H^4 := cost.trans (by
    have a : 2*n.size+7 ≤ H^2 := by nlinarith
    exact (Rate.times (Rate.small len) a).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have div : n.size*(2*((r+2).size+1)+2) ≤ H^3 := Rate.times (Rate.small len)
    (show 2*((r+2).size+1)+2 ≤ H^2 by nlinarith)
  have a := Rate.plus two (Rate.plus two (Rate.small len) ll) k.2
  have b := Rate.plus two (Rate.plus two a y.2) (Rate.small yl)
  have c := Rate.plus two (Rate.plus two (Rate.plus two b div) e.2) z.2
  have h := c.trans (Nat.pow_le_pow_right (by omega : 0 < H) (by decide : _ ≤ 40))
  unfold H at h
  rw [← pow_mul,show (r+1)*40 = 40*r+40 by ring] at h
  exact h

#print axioms startWord_spec
end CorrelationClustering.Astra.Exec.Bits
