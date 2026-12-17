import CorrelationClustering.AstraDenseCluster

namespace CorrelationClustering.Astra.Exec.Bits
variable {α : Type*} [DecidableEq α] {test : α → α → Bool × ℕ} {k : ℕ}

def hasKey (cmp : α → α → Bool × ℕ) (x : α) : List α → Bool × ℕ
  | [] => (false,1)
  | y::ys =>
    let z := cmp x y
    if z.1 then (true,z.2+1) else
      let t := hasKey cmp x ys
      (t.1,t.2+(z.2+1))

def searchFee (n k : ℕ) := n*(k+1)+1

theorem hasKey_spec (ok : KeyCost test k) (x : α) (ys : List α) :
    (hasKey test x ys).1 = decide (x ∈ ys) ∧ (hasKey test x ys).2 ≤ searchFee ys.length k := by
  induction ys with
  | nil => simp [hasKey,searchFee]
  | cons y ys ih =>
    obtain ⟨eq,le⟩ := ok x y
    unfold searchFee at *
    simp only [hasKey,eq,decide_eq_true_eq,List.length_cons,Nat.succ_mul]
    by_cases h : x = y
    · subst y; simp
      all_goals omega
    · simp [h,ih.1]
      all_goals omega

def uniqueKeys (cmp : α → α → Bool × ℕ) : List α → List α × ℕ
  | [] => ([],0)
  | x::xs =>
    let t := uniqueKeys cmp xs
    let hit := hasKey cmp x t.1
    (if hit.1 then t.1 else x::t.1,t.2+(hit.2+1))

def uniqueFee (n k : ℕ) := n*(searchFee n k+1)

theorem uniqueKeys_spec (ok : KeyCost test k) (xs : List α) :
    (uniqueKeys test xs).1 = xs.dedup ∧ (uniqueKeys test xs).2 ≤ uniqueFee xs.length k := by
  induction xs with
  | nil => simp [uniqueKeys,uniqueFee]
  | cons x xs ih =>
    obtain ⟨hit,le⟩ := hasKey_spec ok x xs.dedup
    have size : xs.dedup.length ≤ xs.length := (List.dedup_sublist xs).length_le
    simp only [uniqueKeys,ih.1,hit,decide_eq_true_eq,List.mem_dedup,List.length_cons]
    constructor
    · split
      · exact (List.dedup_cons_of_mem ‹_›).symm
      · exact (List.dedup_cons_of_notMem ‹_›).symm
    · rw [uniqueFee,Nat.succ_mul]
      apply Nat.add_le_add
      · apply ih.2.trans
        unfold uniqueFee searchFee
        gcongr; omega
      · apply Nat.add_le_add_right
        apply le.trans
        unfold searchFee
        gcongr; omega

theorem unique_card [Fintype α] {xs : List α} (all : ∀ i, i ∈ xs) :
    xs.dedup.length = Fintype.card α := by
  have eq : xs.dedup.toFinset = Finset.univ := by ext j; simp [all j]
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup xs),eq,Finset.card_univ]

#print axioms hasKey_spec
#print axioms uniqueKeys_spec
#print axioms unique_card
end CorrelationClustering.Astra.Exec.Bits
