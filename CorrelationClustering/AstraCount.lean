import CorrelationClustering.AstraGenerate
import CorrelationClustering.AstraEval
import CorrelationClustering.AstraRun

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- One unit per node, one per entry of its distance matrix and one per
candidate radius in every allocated grid, including untested suffixes.
Also charge measured table reads, mixture arithmetic, ball scans and center scoring. -/
def slots (n : ℕ) : Price V := fun s _ D Z _ reads =>
  if s = 0 then 1 else
    1 + n*n + ⌊D / (32 * (1 / (128 * (Z : ℚ))))⌋₊ + rounds n * (2 * rounds n) + reads

def perNode (n r : ℕ) := 1 + n*n + 16 * 524288^r * n^(2*r+2) + n * (2*n) +
  (n^2 * (6*n+2)^r + (gridCap n n (16 * 524288^r * n^(2*r+2)) + dataCap n n))

theorem slots_bound (n r : ℕ) (w : Col V → ℚ) (hn : 0 < n) :
    Bounded n r w (slots n) (perNode n r) := by
  intro i s _ D Z _ depth hd scale _ reads bound
  obtain ⟨outer,inner⟩ := grid_bound hn scale (by omega) D hd
  unfold slots perNode
  split
  · omega
  apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left outer _)
    (Nat.mul_le_mul (rounds_le hn) inner))
  apply bound.trans
  have k := rounds_le hn
  unfold gridCap partitionCap dataCap jobsCap
  gcongr

/-- One unit per entry and per inequality. This counts every term even
when a rejected candidate can be discarded after inspecting a prefix. -/
def entries (input : List (Row V)) := (input.map (fun row => row.terms.length + 1)).sum

def checkCap (n r : ℕ) := (n*(n+2) + (n^2+1)^r * (n^4*(n+8))) * (n+4)

theorem entries_bound (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    entries (rows vs pos neg B r) ≤ checkCap vs.length r := by
  have cap (rs : List (Row V)) (sm : Small vs.length r rs) :
      entries rs ≤ rs.length * (vs.length+4) := by
    induction rs with
    | nil => simp [entries]
    | cons h t ih =>
      have first := (sm h List.mem_cons_self).1
      have tail := ih (fun row hr => sm row (List.mem_cons_of_mem _ hr))
      simp only [entries,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at tail ⊢
      omega
  exact (cap _ (rows_small all nd pos neg B r hb)).trans
    (Nat.mul_le_mul_right _ (rows_bound vs pos neg B r))

/-- Keep the successful table so the top-level solver is called just
once per attempted budget. The fee can count calls or full row scans. -/
def seekWith (solver : Solver V) (xs : List V) (pos neg : V → Finset V) (r : ℕ)
    (fee : List (Row V) → ℕ → ℕ) : ℕ → Option (ℕ × (Col V → ℚ)) × ℕ
  | 0 =>
    let out := generate xs pos neg 0 r
    let rs := out.1
    let w := solver rs
    (if check w rs then some (0,w) else none,fee rs out.2)
  | k+1 =>
    let prev := seekWith solver xs pos neg r fee k
    match prev.1 with
    | some _ => prev
    | none =>
      let out := generate xs pos neg (k+1) r
      let rs := out.1
      let w := solver rs
      (if check w rs then some (k+1,w) else none,prev.2 + fee rs out.2)

theorem seekWith_spec (solver : Solver V) (xs : List V) (pos neg : V → Finset V)
    (r : ℕ) (fee : List (Row V) → ℕ → ℕ) (C : ℕ)
    (cap : ∀ b ≤ xs.length, ∀ u ≤ genCap xs.length r, fee (rows xs pos neg b r) u ≤ C) (k : ℕ) (hk : k ≤ xs.length) :
    let out := seekWith solver xs pos neg r fee k
    out.1 = (scan (accepted solver xs pos neg r) k).map
      (fun b => (b,solver (rows xs pos neg b r))) ∧ out.2 ≤ (k+1)*C := by
  induction k with
  | zero =>
    simp only [seekWith,scan,accepted,zero_add,one_mul,(generate_spec xs pos neg 0 r).1]
    split <;> exact ⟨rfl,cap 0 hk _ (generate_spec xs pos neg 0 r).2⟩
  | succ k ih =>
    obtain ⟨eq,le⟩ := ih (by omega)
    rw [seekWith,scan]
    simp only [eq]
    cases prev : scan (accepted solver xs pos neg r) k with
    | some b =>
      exact ⟨eq.trans (by rw [prev]),le.trans (Nat.mul_le_mul_right _ (by omega))⟩
    | none =>
      simp only [Option.map_none,accepted,(generate_spec xs pos neg (k+1) r).1]
      have h := Nat.add_le_add le (cap (k+1) hk _ (generate_spec xs pos neg (k+1) r).2)
      rw [← Nat.succ_mul] at h
      split <;> exact ⟨rfl,h⟩

def seek (solver : Solver V) (xs : List V) (pos neg : V → Finset V) (r : ℕ)
    (fee : List (Row V) → ℕ) := seekWith solver xs pos neg r (fun rs _ => fee rs)

theorem seek_spec (solver : Solver V) (xs : List V) (pos neg : V → Finset V)
    (r : ℕ) (fee : List (Row V) → ℕ) (C : ℕ)
    (cap : ∀ b ≤ xs.length, fee (rows xs pos neg b r) ≤ C) (k : ℕ) (hk : k ≤ xs.length) :
    let out := seek solver xs pos neg r fee k
    out.1 = (scan (accepted solver xs pos neg r) k).map
      (fun b => (b,solver (rows xs pos neg b r))) ∧ out.2 ≤ (k+1)*C :=
  seekWith_spec solver xs pos neg r (fun rs _ => fee rs) C (fun b hb _ _ => cap b hb) k hk

theorem seek_calls (solver : Solver V) (xs : List V) (pos neg : V → Finset V) (r : ℕ) :
    (seek solver xs pos neg r (fun _ => 1) xs.length).2 ≤ xs.length + 1 := by
  simpa only [mul_one] using
    (seek_spec solver xs pos neg r (fun _ => 1) 1 (fun _ _ => le_rfl) _ le_rfl).2

/-- The zero branch reads the base distances once. Forming the keys
twice costs two more matrix passes and a row comparison takes at most n
rational comparisons. -/
def zeroTable (xs : List V) (w : Col V → ℚ) :=
  let d := matrix xs (distance w)
  let out := labelTable xs (fun x => xs.map (d x))
  (out.1,3*xs.length^2 + out.2*xs.length)

def zeroCap (n : ℕ) := 3*n^2 + n^2*n

theorem zeroTable_spec (all : ∀ x, x ∈ vs) (w : Col V → ℚ) :
    (zeroTable vs w).1 = zeroLabels vs w ∧ (zeroTable vs w).2 ≤ zeroCap vs.length := by
  simp only [zeroTable,matrix_eq all]
  obtain ⟨eq,le⟩ := labelTable_spec all (fun x => vs.map (distance w x))
  exact ⟨eq,Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _⟩

def rowFee (rs : List (Row V)) (gen : ℕ) := gen + entries rs

/-- Count checked entries and rounding slots. Zero-budget row comparison
uses one cached matrix. Empty inputs have no labels to evaluate. -/
def cached (solver : Solver V) (xs : List V) (pos neg : V → Finset V) (r : ℕ) : Result V :=
  let n := xs.length
  let out := seekWith solver xs pos neg r rowFee n
  match out.1 with
  | none => (id,out.2)
  | some (B,w) =>
    if n = 0 then (id,out.2)
    else if B = 0 then
      let z := zeroTable xs w
      (z.1,out.2 + z.2)
    else
      let a := evaluate xs B (slots n) r xs.toFinset 1 ((rootA n r)^2) w
      (a.1,out.2 + a.2)

def slotCap (n r : ℕ) := (n+1)*(genCap n r + checkCap n r) + zeroCap n + (n+2)^r * perNode n r

theorem cached_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (solver : Solver V) (pos neg : V → Finset V) (r : ℕ) :
    (cached solver vs pos neg r).1 = run solver vs pos neg r ∧
    (cached solver vs pos neg r).2 ≤ slotCap vs.length r := by
  obtain ⟨eq,le⟩ := seekWith_spec solver vs pos neg r rowFee (genCap vs.length r + checkCap vs.length r)
    (fun b hb _ gen => Nat.add_le_add gen (entries_bound all nd pos neg b r hb)) _ le_rfl
  unfold cached run search slotCap
  simp only [eq]
  cases scan (accepted solver vs pos neg r) vs.length with
  | none => exact ⟨rfl,by simp only [Option.map_none]; omega⟩
  | some B =>
    simp only [Option.map_some]
    split
    next empty =>
      refine ⟨funext fun x => ?_,by omega⟩
      have h := all x
      simp [List.length_eq_zero_iff.mp empty] at h
    next ne =>
      rw [roundArray]
      split
      · obtain ⟨same,bound⟩ := zeroTable_spec all (solver (rows vs pos neg B r))
        exact ⟨same,(Nat.add_le_add le bound).trans (Nat.le_add_right _ _)⟩
      · let w := solver (rows vs pos neg B r)
        obtain ⟨same,bound⟩ := root_eval all nd B r w (slots vs.length) _
          (slots_bound _ _ _ (by omega))
        exact ⟨same,Nat.add_le_add (le.trans (Nat.le_add_right _ _)) bound⟩

#print axioms zeroTable_spec
#print axioms slots_bound
#print axioms seek_calls
#print axioms cached_spec
end CorrelationClustering.Astra.Exec
