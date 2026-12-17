import CorrelationClustering.AstraFetchCost
import CorrelationClustering.AstraReadKeys

namespace CorrelationClustering.Astra.Exec.Bits.Read
variable {n : ℕ}

def blocks (n k : ℕ) : ℕ → Tape → Option (List (Block n)) × ℕ
  | 0, s => (if s.isEmpty then some [] else none,1)
  | j+1, s =>
    let a := index n k s
    match a.1 with
    | none => (none,a.2+1)
    | some (z,t) =>
      let b := blocks n k j t
      (b.1.map (z :: ·),a.2+b.2+2)

theorem blocks_spec (xs : List (Block n)) (ok : ∀ z ∈ xs, ∀ x ∈ z.1, valid x)
    (k : ℕ) (large : massBits (xs.map encode) ≤ k) :
    let ss := xs.map encode
    (blocks n k xs.length ss.flatten).1 = some xs ∧
    (blocks n k xs.length ss.flatten).2 ≤ 16*massBits ss+1 := by
  induction xs with
  | nil => simp [blocks,massBits]
  | cons z xs ih =>
    have len : massBits ((z::xs).map encode) = (encode z).length+massBits (xs.map encode) := by
      simp [massBits]
    rw [len] at large
    obtain ⟨eq,le⟩ := reads_index n z (ok z List.mem_cons_self) k (by omega)
      (xs.map encode).flatten
    obtain ⟨t,c⟩ := ih (fun i hi => ok i (List.mem_cons_of_mem _ hi)) (by omega)
    dsimp only
    rw [len]
    simp only [List.length_cons,List.map_cons,List.flatten_cons,blocks,eq,t,Option.map_some]
    exact ⟨trivial,by omega⟩

#print axioms blocks_spec
end CorrelationClustering.Astra.Exec.Bits.Read
