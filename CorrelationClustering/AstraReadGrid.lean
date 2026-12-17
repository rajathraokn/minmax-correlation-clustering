import CorrelationClustering.AstraJointPivot

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ α : Type*}

/-- Materialize the entries and sum the charges of those same reads. -/
def gatherGrid (f : κ → α × ℕ) : List κ → List (κ × α) × ℕ
  | [] => ([],0)
  | i::is =>
    let cell := f i
    let tail := gatherGrid f is
    ((i,cell.1)::tail.1,cell.2+tail.2)

theorem gatherGrid_spec (f : κ → α × ℕ) (g : κ → α) {u : ℕ}
    (h : ∀ i, (f i).1 = g i ∧ (f i).2 ≤ u) (ks : List κ) :
    (gatherGrid f ks).1 = ks.map (fun i => (i,g i)) ∧ (gatherGrid f ks).2 ≤ ks.length * u := by
  induction ks with
  | nil => simp [gatherGrid]
  | cons i is ih =>
    simp only [gatherGrid,List.map_cons,List.length_cons,Nat.succ_mul,ih.1,(h i).1]
    exact ⟨trivial,(Nat.add_le_add (h i).2 ih.2).trans_eq (add_comm _ _)⟩

def replaceGrid (ks : List κ) (cmp : κ → κ → Bool × ℕ) (t : GridWords κ)
    (v : List (κ × Fraction)) (j : κ) :=
  gatherGrid (fun i => gatherGrid (fun l =>
    let q := cmp l j
    let x := if q.1 then paidRead cmp i (0,1) v else paidProbe cmp t i l
    (x.1,q.2+x.2+1)) ks) ks

variable [DecidableEq κ] {ks : List κ} {cmp : κ → κ → Bool × ℕ} {k : ℕ}

theorem replaceGrid_spec (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k) (A : Elim.Mat κ)
    (a : κ → ℚ) (j : κ) :
    let z := replaceGrid ks cmp (rowsOf ks (encodeMat A)) (ks.map fun i => (i,word (a i))) j
    z.1 = rowsOf ks (encodeMat (A.updateCol j a)) ∧
    z.2 ≤ ks.length^2 * (k + readFee ks.length k + 1) := by
  dsimp only [replaceGrid,rowsOf]
  rw [sq,mul_assoc]
  apply gatherGrid_spec
  intro i
  apply gatherGrid_spec
  intro l
  obtain ⟨eq,le⟩ := ok l j
  obtain ⟨ev,lv⟩ := paidRead_spec ok i (0,1) (ks.map fun u => (u,word (a u)))
  have read : Elim.read i (0,1) (ks.map fun u => (u,word (a u))) = word (a i) :=
    congrFun (Elim.store_eq all (0,1) (fun u => word (a u))) i
  rw [read] at ev
  rw [List.length_map] at lv
  obtain ⟨em,lm⟩ := paidProbe_spec all ok (encodeMat A) i l
  rw [fill_eq all] at em
  change (paidProbe cmp (ks.map fun u => (u,ks.map fun v => (v,encodeMat A u v))) i l).1 = _ at em
  simp only [eq,decide_eq_true_eq]
  by_cases e : l = j
  · simp only [if_pos e,ev]
    refine ⟨by simp [encodeMat,e],Nat.add_le_add_right (Nat.add_le_add le ?_) _⟩
    unfold readFee
    omega
  · simp only [if_neg e,em]
    exact ⟨by simp [encodeMat,e,Matrix.updateCol_apply],Nat.add_le_add_right (Nat.add_le_add le lm) _⟩

#print axioms replaceGrid_spec
end CorrelationClustering.Astra.Exec.Bits
