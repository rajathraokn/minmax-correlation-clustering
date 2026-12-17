import CorrelationClustering.AstraSourcePass

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceCover (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n)) (L k : ℕ) :
    ℕ → Finset (Fin n) → ((List (SourcePass n xs.length) × ℕ) × ℕ) × ℕ
  | 0, _ => ((([],0),0),0)
  | j+1, T =>
    let p := sourcePartition xs get (enumerate xs U) T (2*k) L 1 2
    let a := sourceCover xs get U L k j (T \ p.1.1.1.2)
    (((p.1.1.1 :: a.1.1.1,p.1.1.2+a.1.1.2),p.1.2+a.1.2),p.2+a.2)

theorem sourceCover_spec (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (U : Finset (Fin n)) (L k j : ℕ) (T : Finset (Fin n)) :
    viewWork (List.map viewPass) (sourceCover xs get U L k j T) =
      indexedCover xs get U L k j T := by
  induction j generalizing T with
  | zero => rfl
  | succ j ih =>
    rw [sourceCover,indexedCover]
    simp only [← sourcePartition_spec,← ih,viewWork,viewPass,List.map_cons]

#print axioms sourceCover_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceGrid (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :=
  let pts := enumerate xs S
  let p := sourcePartition xs get pts pts.toFinset m u k m
  let U := pts.toFinset \ p.1.1.1.2
  let t := indexedLight xs get U (256*u) M
  let a := sourceCover xs get U L k k t.1
  (((((p.1.1.1.1,U),a.1.1.1),p.1.1.2+a.1.1.2),p.1.2+a.1.2),p.2+t.2+a.2)

theorem sourceGrid_spec (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) :
    viewWork (fun a => (viewPass a.1,a.2.map viewPass)) (sourceGrid xs get S m u L k M) =
      indexedGrid xs get S m u L k M := by
  simp only [sourceGrid,indexedGrid,← sourcePartition_spec,← sourceCover_spec,
    viewWork,viewPass]

#print axioms sourceGrid_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
