import CorrelationClustering.AstraSize

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*}

/-- Charge one for each history emitted at each depth, including the
empty word. The same suffix list serves all choices of the new pair. -/
def wordMeter (xs : List V) : ℕ → List (History V) × ℕ
  | 0 => ([[]],1)
  | r+1 =>
    let tail := wordMeter xs r
    let hs := [] :: xs.flatMap fun a => xs.flatMap fun b => tail.1.map (s(a,b) :: ·)
    (hs,tail.2+hs.length)

theorem wordMeter_spec (xs : List V) (r : ℕ) :
    (wordMeter xs r).1 = words xs r ∧
    (wordMeter xs r).2 ≤ (r+1)*(xs.length^2+1)^r := by
  induction r with
  | zero => simp [wordMeter,words]
  | succ r ih =>
    rw [wordMeter]
    simp only [ih.1]
    constructor
    · rw [words]
    · rw [Nat.succ_mul (r+1)]
      exact Nat.add_le_add (ih.2.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (by omega)))) (by
          simpa only [words] using words_bound xs (r+1))

variable [DecidableEq V]

/-- Count the depth test, geometry and triangle instances, and the
neighborhood scans in the consistency blocks. Each advance invocation
performs one membership test per vertex. -/
def block (xs : List V) (pos : V → Finset V) (B r : ℕ) (h : History V) :=
  let n := xs.length
  let base := quad xs (geometry xs h)
  let fixed := (r+1) + n^4*(n+1)
  if h.length < r then
    (base ++ quad xs (advance xs pos B h),fixed + n^4*(n+1))
  else (base,fixed)

def blockCap (n r : ℕ) := (r+1) + n^4*(n+1) + n^4*(n+1)

theorem block_spec (xs : List V) (pos : V → Finset V) (B r : ℕ) (h : History V) :
    (block xs pos B r h).1 = quad xs (geometry xs h) ++
      (if h.length < r then quad xs (advance xs pos B h) else []) ∧
    (block xs pos B r h).2 ≤ blockCap xs.length r := by
  by_cases e : h.length < r <;> simp [block,e,blockCap]

/-- One measured pass produces all rows. Charge both top-level
neighborhood scans and the upper-bound comparisons separately. -/
def generate (xs : List V) (pos neg : V → Finset V) (B r : ℕ) :=
  let hs := wordMeter xs r
  let parts := hs.1.map (block xs pos B r)
  (xs.flatMap (top xs pos neg B) ++ parts.flatMap Prod.fst,
    3*xs.length^2 + hs.2 + (parts.map Prod.snd).sum)

def genCap (n r : ℕ) :=
  3*n^2 + (r+1)*(n^2+1)^r + (n^2+1)^r * blockCap n r

theorem generate_spec (xs : List V) (pos neg : V → Finset V) (B r : ℕ) :
    (generate xs pos neg B r).1 = rows xs pos neg B r ∧
    (generate xs pos neg B r).2 ≤ genCap xs.length r := by
  have one := block_spec xs pos B r
  have charge (hs : List (History V)) :
      ((hs.map (block xs pos B r)).map Prod.snd).sum ≤ hs.length * blockCap xs.length r := by
    induction hs with
    | nil => simp
    | cons h hs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul hs.length,
        add_comm (hs.length * _)]
      exact Nat.add_le_add (one h).2 ih
  obtain ⟨eq,bound⟩ := wordMeter_spec xs r
  simp only [generate,eq]
  constructor
  · simp only [rows,List.flatMap_map,Function.comp_def,fun h => (one h).1]
  · exact Nat.add_le_add (Nat.add_le_add_left bound _)
      ((charge _).trans (Nat.mul_le_mul_right _ (words_bound xs r)))

#print axioms generate_spec
end CorrelationClustering.Astra.Exec
