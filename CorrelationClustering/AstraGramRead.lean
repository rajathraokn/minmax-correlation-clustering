import CorrelationClustering.AstraIndexPacket

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*}

abbrev Load (ι : Type*) := ι → ℤ × ℕ

/-- Each multiplication uses the two values obtained by the charged reads. -/
def loadDot (w : ℕ) (u v : Load ι) : List ι → Output
  | [] => ((0,1),0)
  | j::js =>
    let x := u j
    let y := v j
    let p := times (w+1) (word x.1) (word y.1)
    let z := loadDot w u v js
    ((plus (w+1) p.1 z.1).1,z.2 + (x.2+y.2))

theorem loadDot_spec (w : ℕ) (u v : Load ι) (us : List ι) {b : ℕ}
    (hu : ∀ i, (u i).2 ≤ b) (hv : ∀ i, (v i).2 ≤ b) :
    let z := loadDot w u v us
    z.1 = (accumulate w (fun j => word (u j).1) (fun j => word (v j).1) us).1 ∧
    z.2 ≤ (2*us.length)*b := by
  induction us with
  | nil => simp [loadDot,accumulate]
  | cons j js ih =>
    simp only [loadDot,accumulate,ih.1,List.length_cons,Nat.mul_succ,add_mul,two_mul b]
    exact ⟨trivial,Nat.add_le_add ih.2 (Nat.add_le_add (hu j) (hv j))⟩

variable [DecidableEq κ] {ks : List κ}
def readGram (ks : List κ) (us : List ι) (w : ℕ) (T : κ → Load ι) (c : Load ι) :=
  let dot := fun u v =>
    let z := loadDot w u v us
    ((z.1.1 : ℚ),z.2)
  let g := charged ks (fun _ => (0 : ℚ)) fun i => charged ks 0 fun j => dot (T i) (T j)
  let d := charged ks 0 fun j => dot (T j) c
  ((Matrix.of g.1,d.1),g.2+d.2)

theorem readGram_spec (all : ∀ j, j ∈ ks) (us : List ι) (w : ℕ)
    (T : κ → Load ι) (c : Load ι) {b : ℕ} (ht : ∀ j i, (T j i).2 ≤ b)
    (hc : ∀ i, (c i).2 ≤ b) :
    let z := readGram ks us w T c
    z.1 = indexGram ks us w (Matrix.of fun i j => (T j i).1) (fun i => (c i).1) ∧
    z.2 ≤ gramLoads us.length ks.length * b := by
  constructor
  · have g (i j : κ) := (loadDot_spec w (T i) (T j) us (ht i) (ht j)).1
    have d (j : κ) := (loadDot_spec w (T j) c us (ht j) hc).1
    simp only [readGram,indexGram,Elim.table_eq all,Elim.store_eq all,charged_eq all,
      Matrix.of_apply,g,d]
  · unfold gramLoads
    rw [sq,mul_assoc,add_mul,mul_assoc]
    refine Nat.add_le_add (charged_cost _ _ _ (fun i => charged_cost _ _ _ (fun j => ?_)))
      (charged_cost _ _ _ (fun j => ?_))
    · exact (loadDot_spec w _ _ us (ht i) (ht j)).2
    · exact (loadDot_spec w _ _ us (ht j) hc).2

#print axioms loadDot_spec
#print axioms readGram_spec
end CorrelationClustering.Astra.Exec.Bits
