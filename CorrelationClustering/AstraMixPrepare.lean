import CorrelationClustering.AstraMixQuery
import CorrelationClustering.AstraMixRate

namespace CorrelationClustering.Astra.Exec.Mix
open LP
variable {V : Type*} [DecidableEq V] {xs : List V} {s r i : ℕ}

def prepare (xs : List V) (read : Query V) (d : V → V → ℚ) (F : Finset (Sym2 V)) (K : ℕ) :=
  let z := edges xs F
  (query read d z.1 K,z.2)

theorem prepare_spec (all : ∀ i, i ∈ xs) (read : Query V) (w : Col V → ℚ)
    (val : values read = w) (safe : SafeState xs.length r (s+1) w)
    (cost : Budget read (s+1) (allowance xs.length r i))
    (qs : List V) (many : 1 < qs.toFinset.card) (size : qs.toFinset.card ≤ xs.length) :
    let K := qs.toFinset.card
    let F := tree w qs
    let z := prepare xs read (distance w) F K
    values z.1 = update w F K ∧ Budget z.1 s (allowance xs.length r (i+1)) ∧
    z.2 ≤ listCap xs.length := by
  subst w
  intro K F z
  have sm : F.card ≤ xs.length := (tree_size _ qs).trans size
  obtain ⟨nd,eq,le⟩ := edges_spec all F
  refine ⟨(query_eq read _ K nd).trans (by rw [eq]),?_,?_⟩
  · have ne := Finset.card_pos.mp (show 0 < qs.toFinset.card by omega)
    have a := query_cost read safe cost qs ne size _ nd eq
    have m : (edges xs F).1.length ≤ xs.length := by
      rwa [← List.toFinset_card_of_nodup nd,eq]
    exact fun c hc => (a c hc).trans (query_step r i (by omega) m)
  · exact le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left sm _) sm))

theorem matrix_le (xs : List V) (read : Query V) (depth : i ≤ r)
    (cost : Budget read s (allowance xs.length r i)) :
    (readMatrix xs read).2 ≤ xs.length^2 * allowance xs.length r r := by
  let root : Query V := fun c => read ([],c.2)
  have pay : ∀ c, (root c).2 ≤ allowance xs.length r r := fun c =>
    (cost ([],c.2) (Nat.zero_le _)).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) depth))
  exact readMatrix_le xs root _ pay

#print axioms prepare_spec
#print axioms matrix_le
end CorrelationClustering.Astra.Exec.Mix
