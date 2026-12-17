import CorrelationClustering.AstraIndexedRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem crossPayload (x : ℚ) (j : ℤ) (d : ℕ) :
    payloadBits x + (j.natAbs.size + d.size + 1) ≤ (cross x j d).2 := by
  simp only [payloadBits,cross,span]
  omega

#print axioms crossPayload
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem testPayload (x : ℚ) (j : ℤ) (d : ℕ) :
    payloadBits x ≤ (test x j d).2 := by
  unfold test
  split <;> dsimp only
  · have := crossPayload x 0 1
    omega
  · have := crossPayload x j d
    omega

#print axioms testPayload
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

abbrev ReadBill (n : ℕ) := Col (Fin n) → ℕ

def tableTraffic (xs : List (Fin n)) (bill : ReadBill n) :=
  ((xs.product xs).map fun p => bill ([],p.1,p.2,p.1,p.2)).sum

theorem tableTraffic_le (xs : List (Fin n)) (w : Query (Fin n)) (bill : ReadBill n)
    (C : ℕ) (h : ∀ c, bill c ≤ C*(w c).2) :
    tableTraffic xs bill ≤ C*(meterMatrix xs w).2 := by
  simp only [tableTraffic,meterMatrix,List.map_map,Function.comp_def]
  induction xs.product xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (h _) ih

#print axioms tableTraffic_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

def trafficFactor (n m : ℕ) := 1 + m^2 * (2*vertexFee n)

def readBits (a : ℚ × ℕ) := a.2 + payloadBits a.1

def mixTraffic (get : Fin n → Fin n → ℚ × ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => readBits (get a b) + readBits (get b a),fun _ _ => Nat.add_comm _ _⟩

theorem mixTraffic_le (xs : List (Fin n)) (w : Query (Fin n)) (p : Sym2 (Fin n)) :
    let get := (meterMatrix xs w).1
    mixTraffic get p ≤ trafficFactor n xs.length * (prob (fun a b => (get a b).1) p).2 := by
  induction p using Sym2.ind with
  | h a b =>
    let get := (meterMatrix xs w).1
    let x := (get a b).1
    let y := (get b a).1
    change readBits (get a b) + readBits (get b a) ≤ _ * (cell x y).2
    have pay : payloadBits x + payloadBits y + 2 ≤ (cell x y).2 :=
      (Nat.add_le_add_right (crossPayload x y.num y.den) 2).trans (cell_paid x y)
    have key (i j) : (get i j).2 ≤ xs.length^2 * (2*vertexFee n) := (meterMatrix_spec xs w).2 i j
    have two := Nat.mul_le_mul_left (xs.length^2 * (2*vertexFee n)) (show 2 ≤ (cell x y).2 by omega)
    rw [trafficFactor,add_mul,one_mul]
    unfold readBits
    have := key a b
    have := key b a
    dsimp only [x,y] at *
    omega

#print axioms mixTraffic_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

def foldTraffic (get : Fin n → Fin n → ℚ × ℕ) (bill : Sym2 (Fin n) → ℕ)
    (ps : List (Sym2 (Fin n))) := (ps.map fun p => bill p + mixTraffic get p).sum

theorem foldTraffic_le (xs : List (Fin n)) (w : Query (Fin n))
    (sub : Sym2 (Fin n) → ℚ × ℕ) (bill : Sym2 (Fin n) → ℕ)
    (h : ∀ p, bill p ≤ trafficFactor n xs.length * (sub p).2) (ps : List (Sym2 (Fin n))) :
    let get := (meterMatrix xs w).1
    foldTraffic get bill ps ≤ trafficFactor n xs.length *
      (Mix.fold (fun a b => (get a b).1) sub ps).2 := by
  intro get
  let d := fun a b => (get a b).1
  unfold foldTraffic
  induction ps with
  | nil => simp [Mix.fold]
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_comm]
    simp only [Mix.fold,mul_add]
    apply Nat.add_le_add ih
    exact (Nat.add_le_add (h p) (mixTraffic_le xs w p)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

#print axioms foldTraffic_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

def queryTraffic (get : Fin n → Fin n → ℚ × ℕ) (bill : ReadBill n)
    (ps : List (Sym2 (Fin n))) : ReadBill n := fun ⟨h,a,b,x,y⟩ =>
  bill (h,a,b,x,y) + foldTraffic get (fun p => bill (h ++ [p],a,b,x,y)) ps

theorem queryTraffic_le (xs : List (Fin n)) (w : Query (Fin n)) (bill : ReadBill n)
    (h : ∀ c, bill c ≤ trafficFactor n xs.length * (w c).2)
    (ps : List (Sym2 (Fin n))) (K : ℕ) (c : Col (Fin n)) :
    let get := (meterMatrix xs w).1
    queryTraffic get bill ps c ≤ trafficFactor n xs.length *
      (Mix.query w (fun a b => (get a b).1) ps K c).2 := by
  obtain ⟨hist,a,b,x,y⟩ := c
  simp only [queryTraffic,Mix.query,mul_add]
  have z := foldTraffic_le xs w (fun p => w (hist ++ [p],a,b,x,y))
    (fun p => bill (hist ++ [p],a,b,x,y)) (fun p => h _) ps
  exact (Nat.add_le_add (h _) z).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

#print axioms queryTraffic_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem payloadProbes (get : Fin n → Fin n → ℚ × ℕ) (j : ℤ) (L : ℕ)
    (x y : Fin n) (a b : Fin n × Fin n) :
    readBits (get y x) ≤ (probeAt get j L x y).2 ∧
    readBits (get a.1 a.2) + readBits (get b.1 b.2) ≤ (edgeProbe get a b).2 := by
  have p := testPayload (get y x).1 j L
  have q : payloadBits (get a.1 a.2).1 + payloadBits (get b.1 b.2).1 ≤
      (leRat (get a.1 a.2).1 (get b.1 b.2).1).2 :=
    crossPayload _ _ _
  simp only [readBits,probeAt,edgeProbe]
  omega

#print axioms payloadProbes
end CorrelationClustering.Astra.Exec.Bits.Radial
