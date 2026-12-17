import CorrelationClustering.AstraWireOutput

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Alongside the original comparison bill, charge one list frame on entry,
one branch per comparison and both matrix lookups, stopping at a mismatch. -/
def zRow (get : Fin n → Fin n → ℚ × ℕ) (a b : Fin n) :
    List (Fin n) → (Bool × ℕ) × ℕ
  | [] => ((true,0),1)
  | j::js =>
    let x := get a j
    let y := get b j
    let t := Mix.same x.1 y.1
    if t.1 then
      let z := zRow get a b js
      ((z.1.1,t.2+z.1.2),2+x.2+y.2+z.2)
    else ((false,t.2),2+x.2+y.2)

theorem zRow_spec (get : Fin n → Fin n → ℚ × ℕ) (a b : Fin n)
    (xs : List (Fin n)) (C : ℕ) (bound : ∀ i j, (get i j).2 ≤ C) :
    (zRow get a b xs).1 = sameRow (fun i j => (get i j).1) a b xs ∧
    (zRow get a b xs).2 ≤ xs.length * (2+C+C) + 1 := by
  induction xs with
  | nil => simp [zRow,sameRow]
  | cons j js ih =>
    have u := bound a j
    have v := bound b j
    simp only [zRow,sameRow,List.length_cons,Nat.succ_mul]
    split <;> simp only [ih.1] <;> exact ⟨trivial,by omega⟩

#print axioms zRow_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def zFirst (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (b : Fin n) :
    List (Fin n) → (Fin n × ℕ) × ℕ
  | [] => ((b,0),1)
  | a::as' =>
    let t := zRow get a b xs
    if t.1.1 then ((a,t.1.2),2+t.2)
    else
      let z := zFirst xs get b as'
      ((z.1.1,t.1.2+z.1.2),2+t.2+z.2)

theorem zFirst_spec (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (b : Fin n) (ls : List (Fin n)) (C : ℕ) (bound : ∀ i j, (get i j).2 ≤ C) :
    (zFirst xs get b ls).1 = Mix.first xs (fun i j => (get i j).1) b ls ∧
    (zFirst xs get b ls).2 ≤ ls.length * (3+xs.length*(2+C+C)) + 1 := by
  induction ls with
  | nil => simp [zFirst,Mix.first]
  | cons a rest ih =>
    obtain ⟨e,h⟩ := zRow_spec get a b xs C bound
    simp only [zFirst,Mix.first,e,List.length_cons,Nat.succ_mul]
    split <;> simp only [ih.1] <;> exact ⟨trivial,by omega⟩

#print axioms zFirst_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
