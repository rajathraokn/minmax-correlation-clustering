import CorrelationClustering.AstraCramerAccess

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ : Type*} [DecidableEq κ] {ks : List κ}
  {test : κ → κ → Bool × ℕ} {k : ℕ}

abbrev GridWords (κ : Type*) := List (κ × List (κ × Fraction))

def swapped (cmp : κ → κ → Bool × ℕ) (t : GridWords κ) (i j u v : κ) :=
  let a := cmp u i
  let c := cmp u j
  let p := paidProbe cmp t (if a.1 then j else if c.1 then i else u) v
  (p.1,a.2+c.2+p.2)

theorem swapped_spec (all : ∀ i, i ∈ ks) (ok : KeyCost test k) (A : Words κ) (i j u v : κ) :
    let z := swapped test (rowsOf ks A) i j u v
    z.1 = A (Equiv.swap i j u) v ∧ z.2 ≤ k+k+readFee ks.length k := by
  obtain ⟨eq,a⟩ := ok u i
  obtain ⟨eq',c⟩ := ok u j
  have swap : Equiv.swap i j u = if u = i then j else if u = j then i else u := by
    by_cases h : u = i
    · subst u; simp
    by_cases g : u = j
    · subst u; simp [h]
    simp [h,g,Equiv.swap_apply_of_ne_of_ne h g]
  obtain ⟨value,bound⟩ := paidProbe_spec all ok A (Equiv.swap i j u) v
  rw [fill_eq all] at value
  simp only [swapped,eq,eq',decide_eq_true_eq,← swap]
  exact ⟨value,Nat.add_le_add (Nat.add_le_add a c) bound⟩

/-- Count only address and key tests here. Binary arithmetic is charged
by the separate pivot evaluator. -/
def cellProbe (cmp : κ → κ → Bool × ℕ) (b : ℕ) (t : GridWords κ) (i j u v : κ) : Output :=
  let a := cmp u i
  let d := cmp i v
  if a.1 then ((if d.1 then 1 else 0,1),a.2+d.2) else
  let get := swapped cmp t i j
  let x := get u i
  let y := get i i
  let z := get i v
  let r := get u v
  let q := ratio (b+1) x.1 y.1
  let p := times (2*b+1) q.1 z.1
  ((minus (3*b+1) r.1 p.1).1,a.2+d.2+x.2+y.2+z.2+r.2)

def probeFee (p k : ℕ) := 2*k + 4*(k+k+readFee p k) + 2

theorem cellProbe_spec (all : ∀ i, i ∈ ks) (ok : KeyCost test k) (A : Words κ)
    (b : ℕ) (i j u v : κ) :
    let z := cellProbe test b (rowsOf ks A) i j u v
    z.1 = (pivotCell b (fun l => A (Equiv.swap i j l)) i u v).1 ∧
    z.2 ≤ probeFee ks.length k := by
  obtain ⟨ea,a⟩ := ok u i
  obtain ⟨ed,d⟩ := ok i v
  have val (l m : κ) := (swapped_spec all ok A i j l m).1
  have cap (l m : κ) := (swapped_spec all ok A i j l m).2
  simp only [cellProbe,pivotCell,ea,ed,decide_eq_true_eq,val]
  split
  · exact ⟨rfl,by unfold probeFee; omega⟩
  · simp only [val]
    have x := cap u i
    have y := cap i i
    have z := cap i v
    have r := cap u v
    exact ⟨trivial,by unfold probeFee; omega⟩

def probeScan (cmp : κ → κ → Bool × ℕ) (b : ℕ) (t : GridWords κ) (i : κ) :
    List κ → Option κ × ℕ
  | [] => (none,0)
  | j::js =>
    let z := paidProbe cmp t j i
    if nonzero b z.1 then (some j,z.2) else
    let tail := probeScan cmp b t i js
    (tail.1,z.2 + tail.2)

theorem probeScan_spec (all : ∀ i, i ∈ ks) (ok : KeyCost test k) (A : Words κ)
    (b : ℕ) (i : κ) (js : List κ) :
    let z := probeScan test b (rowsOf ks A) i js
    z.1 = js.find? (fun j => nonzero b (A j i)) ∧ z.2 ≤ js.length * readFee ks.length k := by
  induction js with
  | nil => simp [probeScan]
  | cons j js ih =>
    obtain ⟨value,le⟩ := paidProbe_spec all ok A j i
    rw [fill_eq all] at value
    simp only [probeScan,List.find?_cons,value,List.length_cons,Nat.succ_mul]
    cases h : nonzero b (A j i) with
    | false => exact ⟨ih.1,(Nat.add_le_add le ih.2).trans_eq (add_comm _ _)⟩
    | true => exact ⟨rfl,le.trans (Nat.le_add_left _ _)⟩

#print axioms cellProbe_spec
#print axioms probeScan_spec
end CorrelationClustering.Astra.Exec.Bits
