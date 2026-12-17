import CorrelationClustering.AstraTreeRun

namespace CorrelationClustering.Astra.Exec.Mix
variable {α V : Type*} [DecidableEq α] [DecidableEq V]

/-- Count a full membership scan of each input set and each accumulated list. -/
def collect (F : Finset α) : List α → List α × ℕ
  | [] => ([],0)
  | p :: ps =>
    let z := collect F ps
    (if p ∈ F ∧ p ∉ z.1 then p :: z.1 else z.1,z.2 + (1+F.card+z.1.length))

theorem collect_spec (F : Finset α) (ps : List α) :
    let z := collect F ps
    z.1.Nodup ∧ (∀ p, p ∈ z.1 ↔ p ∈ ps ∧ p ∈ F) ∧
    z.2 ≤ ps.length*(1+F.card+F.card) := by
  induction ps with
  | nil => simp [collect]
  | cons p ps ih =>
    obtain ⟨nd,mem,fee⟩ := ih
    have le : (collect F ps).1.length ≤ F.card := by
      rw [← List.toFinset_card_of_nodup nd]
      exact Finset.card_le_card fun i hi => ((mem i).mp (List.mem_toFinset.mp hi)).2
    simp only [collect,List.length_cons,Nat.succ_mul]
    refine ⟨?_,?_,Nat.add_le_add fee (Nat.add_le_add_left le _)⟩
    · split
      next h => exact List.nodup_cons.mpr ⟨h.2,nd⟩
      exact nd
    · intro x
      by_cases e : x = p
      · subst x
        simp only [List.mem_cons,mem]
        split <;> simp [mem] at * <;> tauto
      · split <;> simp [mem,e]

def edges (xs : List V) (F : Finset (Sym2 V)) :=
  collect F ((xs.product xs).map fun p => s(p.1,p.2))

def listCap (n : ℕ) := n*n*(1+n+n)

theorem edges_spec {xs : List V} (all : ∀ i, i ∈ xs) (F : Finset (Sym2 V)) :
    let z := edges xs F
    z.1.Nodup ∧ z.1.toFinset = F ∧ z.2 ≤ xs.length*xs.length*(1+F.card+F.card) := by
  unfold edges
  obtain ⟨nd,mem,cost⟩ := collect_spec F ((xs.product xs).map fun p => s(p.1,p.2))
  have len : (xs.product xs).length = xs.length*xs.length := List.length_product xs xs
  rw [List.length_map,len] at cost
  refine ⟨nd,?_,cost⟩
  ext p
  refine Sym2.inductionOn p (fun a b => ?_)
  rw [List.mem_toFinset,mem,and_iff_right_iff_imp]
  exact fun _ => List.mem_map.mpr ⟨(a,b),by simp [all],rfl⟩

#print axioms edges_spec
end CorrelationClustering.Astra.Exec.Mix
