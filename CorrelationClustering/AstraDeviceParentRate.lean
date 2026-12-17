import CorrelationClustering.AstraDeviceRadixCharge

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem radix_node (read : Query (Fin n)) (m k Z : ℕ) :
    nodeCost read Z (scaleWord k Z).1.1 (passBudget n*k) [] ≤
      800000000*radixSize read m k Z^6 := by
  have a := stored_allowance read m k Z
  have b := matrix_allowance (xs := List.finRange n) (fun _ => List.mem_finRange _) read m k Z
  have c := (radix_pass read m k Z).2.2
  dsimp only [nodeCost,List.length_nil,radixSize] at a b c ⊢
  omega

theorem sibling_rate (read : Query (Fin n)) (r Z W : ℕ) (w : Tape)
    (hn : n+2 ≤ W) (hw : w.length ≤ 2000000000*W)
    (hk : passBudget n*(startWord n r).1.1 ≤ 126*W)
    (hc : nodeCost read Z (scaleWord (startWord n r).1.1 Z).1.1
      (passBudget n*(startWord n r).1.1) [] ≤ 800000000*W) :
    siblingLimit read r Z w ≤ 130000000000000*(n*W+W) := by
  let k := (startWord n r).1.1
  let h := 2*n+2+w.length
  let cap := passBudget n+h
  let fee := 5*siblingUnit read r Z h+6*cap+7
  have hp : passBudget n ≤ 126*W :=
    (Nat.le_mul_of_pos_right _ (show 0 < (startWord n r).1.1 by
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _)).trans hk
  have unit : fee ≤ 25000000000000*W := by
    dsimp only [fee,siblingUnit,h,cap]
    omega
  have total : n*fee ≤ 25000000000000*(n*W) :=
    (Nat.mul_le_mul_left n unit).trans (by rw [Nat.mul_left_comm])
  change 5*(n*fee+1+1+(3*cap+1))+2+1+(3*cap+2)+1+
    (9*(passBudget n*k)+passBudget n+2*w.length) ≤ _
  unfold cap h k
  omega

def depthBound (n k E s : ℕ) :=
  let W := (524288*(k+1))^6*E+s+1
  800000000000000*(n*W+W)

theorem parent_rate (hn : 0 < n) (read : Query (Fin n)) (S U : Finset (Fin n))
    (p : Fin n → Option (Fin n)) (B r countIn Z R : ℕ) (z : Tape) :
    let k := (startWord n r).1.1
    let E := (indexedExecute (List.finRange n) B k 2 S countIn Z read).2
    R ≤ 26000000000000*E+9 →
    5*parentLimit read r Z R (layerSuffix S U p z) ≤ depthBound n k E z.length := by
  intro k E hr
  let W := (524288*(k+1))^6*E+z.length+1
  let m := (count countIn Z).1
  let w := layerSuffix S U p z
  let H := radixSize read m k Z
  let L := (scaleWord k Z).1.2.1
  have root : H^6 ≤ E := radix_charge read B k countIn Z 1 S
  have lin : E ≤ W := by
    have h : E ≤ (524288*(k+1))^6*E := Nat.le_mul_of_pos_left _ (by positivity)
    unfold W
    omega
  have size : n+2 ≤ W := (radix_pass read m k Z).1.trans
    ((Nat.le_self_pow (by decide : 6 ≠ 0) H).trans (root.trans lin))
  have hk : passBudget n*k ≤ 126*W :=
    (Nat.le_mul_of_pos_left _ (show 0 < 5*n+16 by omega)).trans
      ((radix_pass read m k Z).2.2.trans (Nat.mul_le_mul_left _ (root.trans lin)))
  have cap : passBudget n ≤ passBudget n*k := Nat.le_mul_of_pos_right _ (by
    unfold k
    rw [(startWord_spec n r).1]
    exact Nat.succ_pos _)
  have node : nodeCost read Z (scaleWord k Z).1.1 (passBudget n*k) w ≤ 2000000000*W := by
    have a := bottom_allowance read S U p Z (scaleWord k Z).1.1 _ hn cap z
    have b := (radix_node read m k Z).trans (Nat.mul_le_mul_left _ (root.trans lin))
    have c : z.length ≤ W := by unfold W; omega
    unfold w
    omega
  have hw : w.length ≤ 2000000000*W := by unfold nodeCost at node; dsimp only at node; omega
  have light : radixSize read 0 k L^6 ≤ W := calc
    _ ≤ ((524288*(k+1))*H)^6 := Nat.pow_le_pow_left (radix_light read m k Z) 6
    _ = (524288*(k+1))^6*H^6 := mul_pow _ _ _
    _ ≤ (524288*(k+1))^6*E := Nat.mul_le_mul_left _ root
    _ ≤ W := by unfold W; omega
  have s := sibling_rate read r L W w size hw hk
    ((radix_node read 0 k L).trans (Nat.mul_le_mul_left _ light))
  change 5*(siblingLimit read r L w+R+260*nodeCost read Z (scaleWord k Z).1.1
    (passBudget n*k) w) ≤ 800000000000000*(n*W+W)
  omega

#print axioms radix_node
#print axioms sibling_rate
#print axioms parent_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
