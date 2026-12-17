import CorrelationClustering.AstraBinary
import CorrelationClustering.AstraUniform

namespace CorrelationClustering.Astra.Exec
open LP Bits
variable {V : Type*} [DecidableEq V] {vs : List V} {n r : ℕ}

namespace Prepared

/-- Count the bit positions visited by arithmetic after obtaining the
clipped words. Access to those words is counted separately by verify. -/
def binary (p : Prepared V) (k : ℕ) : List (Row V) → Bool × ℕ
  | [] => (true,0)
  | row::rs =>
    let z := p.binaryRow k row
    let tail := p.binary k rs
    (z.1 && tail.1,z.2+tail.2)

theorem binary_spec (p : Prepared V) (ok : Ready n r p) (rs : List (Row V))
    (small : Small n r rs) :
    let k := laneBits n r
    (p.binary k rs).1 = (p.verify rs).1 ∧
    (p.binary k rs).2 ≤ entries rs*(termFee k + k) := by
  induction rs with
  | nil => simp [binary,verify,entries]
  | cons row rs ih =>
    obtain ⟨len,bd,co⟩ := small row List.mem_cons_self
    obtain ⟨same,fee⟩ := p.binaryRow_spec ok row len bd (fun t ht => (co t ht).1)
    obtain ⟨eq,le⟩ := ih (fun t ht => small t (List.mem_cons_of_mem _ ht))
    simp only [binary,verify,same,eq,true_and]
    rw [show entries (row::rs) = (row.terms.length+1) + entries rs by simp [entries],Nat.add_mul]
    exact Nat.add_le_add fee le

end Prepared

def arithmeticCap (n r : ℕ) :=
  checkCap n r * (termFee (laneBits n r) + laneBits n r)

theorem binary_trial (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (b : ℕ) (hb : b ≤ vs.length) (p : Packet vs r) :
    let rs := rows vs pos neg b r
    let out := (prepare p).1.binary (laneBits vs.length r) rs
    out.1 = check (decode (bitBound vs.length r) (unpack p)) rs ∧
    out.2 ≤ arithmeticCap vs.length r := by
  have ready := (prepare_spec all p).1
  obtain ⟨eq,cost⟩ := (prepare p).1.binary_spec ready _ (rows_small all nd pos neg b r hb)
  refine ⟨eq.trans ?_,cost.trans (Nat.mul_le_mul_right _ (entries_bound all nd pos neg b r hb))⟩
  rw [((prepare p).1.verify_spec ready _).1,prepare_eq all]

open Rate in
theorem arithmetic_power (n r : ℕ) :
    (n+1)*arithmeticCap n r ≤ (n+524288)^(16*r+49) := by
  let M := n+524288
  have two : 2 ≤ M := by unfold M; omega
  have one : 1 ≤ M^0 := by simp
  have next (a : ℕ) (ha : a ≤ 4) : n+a ≤ M^1 := small (by unfold M; omega)
  have lanes := plus two (times (next 4 (by decide)) (next 1 (by decide))) (bits_power n r)
  have prod := times lanes (plus two (plus two lanes lanes) one)
  have fee := plus two (plus two (plus two (plus two prod lanes) lanes) one) lanes
  have terms : (n+1)*checkCap n r ≤ M^(4*r+16) :=
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ (genCap n r))).trans
      ((Nat.le_add_right _ _).trans (scan_power n r))
  unfold arithmeticCap
  rw [← Nat.mul_assoc]
  exact (times terms fee).trans (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms Prepared.binary_spec
#print axioms binary_trial
#print axioms arithmetic_power
end CorrelationClustering.Astra.Exec
