import CorrelationClustering.AstraRatioProbe

namespace CorrelationClustering.Astra.Exec.Bits.Ratio
variable {V : Type*} [DecidableEq V] {xs : List V}

def partition (xs : List V) (d : V → V → ℚ) (points : List V) (T : Finset V)
    (m : ℕ) (D t : ℚ) (p q : ℕ) : (Pass V × ℕ) × ℕ :=
  let U := points.toFinset
  let a := scan (passes xs d U T D t p q) ((List.range m).map (Grid.mid D t))
  let r := a.1.1.getD 0
  let outer := memo xs (Grid.ball d U (r+t)) (fun _ => ∅)
  let bad := memo xs (fun x => outer x \ Grid.ball d U (r-t) x) (fun _ => ∅)
  let b := order xs bad outer points.length points T
  let cs := b.1
  let labels := memo xs (fun x => firstCenter (fun y => decide (d y x ≤ r)) cs.1) (fun _ => none)
  let good := T.filter (fun x => fails (bad x) (outer x) cs.1 = 0)
  let accesses := a.1.2 * (T.card * (2*U.card)) + xs.length * (2*U.card + cs.1.length)
  (((labels,good),accesses + cs.2),a.2+b.2)

def cap (n m H : ℕ) := m*H^27+n*(n*H^27)

theorem partition_spec (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (points : List V) (short : points.length ≤ xs.length) (T : Finset V)
    (m : ℕ) (D t : ℚ) (p q : ℕ) {H : ℕ} (big : 16 ≤ H) (size : 2*xs.length ≤ H)
    (hp : p ≤ H) (hq : q ≤ H) :
    let a := partition xs d points T m D t p q
    a.1 = partitionTable xs d points T m D t ((p : ℚ)/q) ∧ a.2 ≤ cap xs.length m H := by
  obtain ⟨eq,le⟩ := scan_spec (passes xs d points.toFinset T D t p q) _ (H^27)
    (passes_eq all nd d _ T D t p q)
    (fun r => score_cost all d _ T r t p q big size hp hq) ((List.range m).map (Grid.mid D t))
  rw [List.length_map,List.length_range] at le
  have b (bad outer : V → Finset V) :=
    order_spec all nd bad outer points.length points T big (by omega)
  simp only [partition,partitionTable,eq,(b _ _).1]
  exact ⟨trivial,Nat.add_le_add le ((b _ _).2.trans
    (Nat.mul_le_mul short (Nat.mul_le_mul_right _ short)))⟩

#print axioms partition_spec
end CorrelationClustering.Astra.Exec.Bits.Ratio
