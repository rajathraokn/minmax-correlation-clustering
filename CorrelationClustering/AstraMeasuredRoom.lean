import CorrelationClustering.AstraIndexedLayer

namespace CorrelationClustering.Astra.Exec.Bits.Radial

theorem lookup_le_room {V : Type*} (xs : List V) (d : V → V → ℚ) (m k Z N : ℕ)
    (hN : N ≤ xs.length) :
    xs.length^2 * (2*vertexFee N) ≤ (room xs d m k Z)^3 := by
  have s := Nat.size_le.mpr (Nat.lt_two_pow_self (n := N))
  have h := (room_bounds xs d m k Z).1
  calc xs.length^2 * (2*vertexFee N) ≤ 6*(xs.length+1)^3 := by
        unfold vertexFee; nlinarith
    _ ≤ (16*(xs.length+1))^3 := by ring_nf; nlinarith
    _ ≤ (room xs d m k Z)^3 := Nat.pow_le_pow_left h 3

#print axioms lookup_le_room
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial

def payloadBits (x : ℚ) := x.num.natAbs.size + x.den.size + 1

theorem widthCell {H cost : ℕ} (big : 16 ≤ H) (key : cost ≤ H^3)
    {x : ℚ} (width : digits x ≤ H) : cost + payloadBits x ≤ H^4 := by
  have b : payloadBits x ≤ 2*H+1 := by unfold digits at width; unfold payloadBits; omega
  have c : H ≤ H^3 := Nat.le_self_pow (by decide) _
  rw [pow_succ H 3]
  have := Nat.mul_le_mul_left (H^3) big
  omega

#print axioms widthCell
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

def widestRead (get : Fin n → Fin n → ℚ × ℕ) : List (Fin n × Fin n) → ℕ × ℕ
  | [] => (0,0)
  | (x,y)::ps =>
    let z := get x y
    let tail := widestRead get ps
    (max (digits z.1) tail.1,z.2 + payloadBits z.1 + tail.2)

theorem widestRead_spec (get : Fin n → Fin n → ℚ × ℕ) (ps : List (Fin n × Fin n))
    (H : ℕ) (big : 16 ≤ H) (key : ∀ i j, (get i j).2 ≤ H^3)
    (width : ∀ i j, digits (get i j).1 ≤ H) :
    (widestRead get ps).1 = widest (fun i j => (get i j).1) ps ∧
    (widestRead get ps).2 ≤ ps.length * H^4 := by
  induction ps with
  | nil => simp [widestRead,widest]
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    simp only [widestRead,widest,ih.1,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
    exact ⟨trivial,Nat.add_le_add (widthCell big (key x y) (width x y)) ih.2⟩

#print axioms widestRead_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

def measuredRoom (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (m k Z : ℕ) :=
  let w := widestRead get (xs.product xs)
  (max (max (16*(xs.length+1)) (16*(m+1))) (max (524288*(k+1)*(Z+1)) w.1),w.2)

theorem measuredRoom_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (read : Query (Fin n)) (m k Z : ℕ) :
    let a := measuredRoom xs (meterMatrix xs read).1 m k Z
    let H := room xs (readMatrix xs read).1 m k Z
    a.1 = H ∧ a.2 ≤ H^6 := by
  obtain ⟨eq,h⟩ := meterMatrix_spec xs read
  rw [← eq]
  let get := (meterMatrix xs read).1
  let d := fun i j => (get i j).1
  let H := room xs d m k Z
  have large : 16*(xs.length+1) ≤ H := (room_bounds xs d m k Z).1
  have size : widest d (xs.product xs) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  obtain ⟨e,b⟩ := widestRead_spec get (xs.product xs) H (by omega)
    (fun i j => (h i j).trans (lookup_le_room xs d m k Z n hn))
    (fun i j => (widest_le _ _ _).mp size (i,j) (by simp [all]))
  constructor
  · simp only [measuredRoom,room,get] at e ⊢
    rw [e]
  · apply b.trans
    change _ ≤ H^6
    have len : (xs.product xs).length = xs.length * xs.length := List.length_product xs xs
    rw [len,← sq,show H^6 = H^2*H^4 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

#print axioms measuredRoom_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

theorem indexed_allowance {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (S : Finset (Fin n)) (K Z k M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) (next : Resume (Fin n)) (fee : ℕ → ℕ → ℕ)
    (hk : K ≤ xs.length+Z) :
    let d := (readMatrix xs read).1
    let m := (count K Z).1
    let p := (scaleWord k Z).1
    let a := indexedLayer xs (meterMatrix xs read).1 S m p.1 p.2.1 k M child next fee
    a.1 = radialLayer xs d S m p.1 p.2.1 k M child (treeChild xs d next) fee ∧
    (measuredRoom xs (meterMatrix xs read).1 m k Z).2 + windowBill xs d S K Z k M + a.2.2 ≤
      2 * reserve xs.length a.2.1 (room xs d m k Z) := by
  intro d m p a
  obtain ⟨eq,b⟩ := indexed_reserve all nd read S K Z k M child next fee hk
  have c := (measuredRoom_spec all read m k Z).2
  refine ⟨eq,?_⟩
  rw [Nat.add_assoc,two_mul]
  exact Nat.add_le_add (c.trans (Nat.le_add_right _ _)) b

#print axioms indexed_allowance
end CorrelationClustering.Astra.Exec.Bits.Radial
