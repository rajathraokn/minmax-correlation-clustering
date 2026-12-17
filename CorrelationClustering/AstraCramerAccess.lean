import CorrelationClustering.AstraCramer

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ α V : Type*} [DecidableEq κ] [DecidableEq V]

/-- Count tests of the list spine and vertex comparisons in a key. -/
def keyTest (xs : List V) (r : ℕ) (u v : Vars xs r) :=
  let t := histTest u.val.1 v.val.1
  (t.1 && decide (u.val.2 = v.val.2),t.2+5)

def KeyCost (test : κ → κ → Bool × ℕ) (k : ℕ) :=
  ∀ u v, (test u v).1 = decide (u = v) ∧ (test u v).2 ≤ k

theorem keyTest_spec {xs : List V} (all : ∀ x, x ∈ xs) (r : ℕ) :
    KeyCost (keyTest xs r) (5*r+6) := by
  intro u v
  obtain ⟨eq,le⟩ := hist_spec u.val.1 v.val.1
  have bound : u.val.1.length ≤ r := (columns_spec all r _).mp (List.mem_toFinset.mp u.property)
  simp only [keyTest,eq]
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,← Prod.ext_iff,Subtype.val_inj]
  · omega

def paidRead (test : κ → κ → Bool × ℕ) (i : κ) (d : α) : List (κ × α) → α × ℕ
  | [] => (d,1)
  | (j,y)::ys =>
    let t := test j i
    if t.1 then (y,t.2) else
      let z := paidRead test i d ys
      (z.1,t.2+z.2)

variable {test : κ → κ → Bool × ℕ} {k : ℕ}

theorem paidRead_spec (ok : KeyCost test k) (i : κ) (d : α) (t : List (κ × α)) :
    (paidRead test i d t).1 = Elim.read i d t ∧
    (paidRead test i d t).2 ≤ t.length*k+1 := by
  induction t with
  | nil => simp [paidRead,Elim.read]
  | cons p ys ih =>
    obtain ⟨j,y⟩ := p
    obtain ⟨eq,le⟩ := ok j i
    rw [paidRead,Elim.read,List.length_cons,Nat.succ_mul]
    simp only [eq,decide_eq_true_eq]
    split <;> simp only [ih.1,true_and] <;> omega

/-- Precompute one list of rows, with a list of cells inside each row. -/
def rowsOf (ks : List κ) (A : Words κ) :=
  ks.map fun i => (i,ks.map fun j => (j,A i j))

def paidProbe (test : κ → κ → Bool × ℕ) (t : List (κ × List (κ × Fraction))) (i j : κ) :=
  let row := paidRead test i [] t
  let cell := paidRead test j (0,1) row.1
  (cell.1,row.2+cell.2)

def readFee (p k : ℕ) := 2*(p*k+1)

theorem paidProbe_spec {ks : List κ} (all : ∀ i, i ∈ ks) (ok : KeyCost test k)
    (A : Words κ) (i j : κ) :
    let z := paidProbe test (rowsOf ks A) i j
    z.1 = (fill ks A).1 i j ∧ z.2 ≤ readFee ks.length k := by
  have row := paidRead_spec ok i [] (rowsOf ks A)
  have cell := paidRead_spec ok j (0,1) (ks.map fun l => (l,A i l))
  have er : Elim.read i [] (rowsOf ks A) = ks.map fun l => (l,A i l) :=
    congrFun (Elim.store_eq all [] (fun u => ks.map fun l => (l,A u l))) i
  have ec : Elim.read j (0,1) (ks.map fun l => (l,A i l)) = A i j :=
    congrFun (Elim.store_eq all (0,1) (A i)) j
  have r := row.1.trans er
  simp only [paidProbe,r,fill_eq all,cell.1,ec]
  have a := row.2
  have b := cell.2
  simp only [rowsOf,List.length_map] at a b
  exact ⟨trivial,by unfold readFee rowsOf; omega⟩

#print axioms keyTest_spec
#print axioms paidProbe_spec
end CorrelationClustering.Astra.Exec.Bits
