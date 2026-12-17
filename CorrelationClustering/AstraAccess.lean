import CorrelationClustering.AstraPacket

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {vs : List V} {r : ℕ}

/-- A history cell needs at most four vertex comparisons for its unordered
pair. Charge one more for the spine test. Stop at the first mismatch. -/
def histTest : History V → History V → Bool × ℕ
  | [], [] => (true,1)
  | a::xs, b::ys =>
    if a = b then
      let z := histTest xs ys
      (z.1,5+z.2)
    else (false,5)
  | _, _ => (false,1)

theorem hist_spec (xs ys : History V) :
    (histTest xs ys).1 = decide (xs = ys) ∧ (histTest xs ys).2 ≤ 5*xs.length+1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [histTest]
  | cons a xs ih =>
    cases ys with
    | nil => simp [histTest]
    | cons b ys =>
      obtain ⟨eq,le⟩ := ih ys
      by_cases e : a = b <;> simp [histTest,e,eq] <;> omega

abbrev Cells (V : Type*) := List (Col V × ℕ)

/-- Scan previously assembled cells. Allow four comparisons for the
remaining vertex tuple and one for the list test at each examined cell. -/
def probeCell (c : Col V) : Cells V → ℕ × ℕ
  | [] => (0,1)
  | (x,a)::tail =>
    let t := histTest x.1 c.1
    if t.1 && decide (x.2 = c.2) then (a,5+t.2)
    else
      let z := probeCell c tail
      (z.1,5+t.2+z.2)

theorem probeCell_spec (c : Col V) (tab : Cells V)
    (ok : ∀ t ∈ tab, t.1.1.length ≤ r) :
    (probeCell c tab).1 = (lookupCount 0 c tab).1 ∧
    (probeCell c tab).2 ≤ tab.length*(5*r+6)+1 := by
  induction tab with
  | nil => simp [probeCell,lookupCount]
  | cons t tail ih =>
    obtain ⟨x,a⟩ := t
    have len : x.1.length ≤ r := ok _ List.mem_cons_self
    obtain ⟨val,cost⟩ := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    obtain ⟨eq,le⟩ := hist_spec x.1 c.1
    rw [probeCell,lookupCount,List.length_cons,Nat.succ_mul]
    simp only [eq,Bool.and_eq_true,decide_eq_true_eq,← Prod.ext_iff]
    split <;> simp only [val,true_and] <;> omega

structure Prepared (V : Type*) where
  den : ℕ
  cells : Cells V

def Prepared.num (t : Prepared V) (c : Col V) :=
  let out := probeCell c t.cells
  (min t.den out.1,out.2+1)

def Prepared.rat (t : Prepared V) (c : Col V) : ℚ := (t.num c).1 / (t.den : ℚ)

def cellCap (n r : ℕ) := (n^2+1)^r * n^4
def accessCap (n r : ℕ) := cellCap n r * (5*r+6) + 3
def buildCap (n r : ℕ) :=
  (r+1)*(n^2+1)^r + (n^2+1)^r * (n+1)^4 + 2*cellCap n r + 1

/-- Produce the column list once per answer. Charge history emissions,
nested vertex loops, mapping numerators, zipping and the denominator test.
The packet type already enforces the upper bound on the denominator. -/
def prepare (p : Packet vs r) : Prepared V × ℕ :=
  let hs := wordMeter vs r
  let cs := hs.1.flatMap fun h => vs.flatMap fun a => vs.flatMap fun b =>
    vs.flatMap fun c => vs.map fun d => (h,a,b,c,d)
  (⟨max 1 p.1.val,cs.zip (p.2.val.map Fin.val)⟩,
    hs.2 + hs.1.length*(vs.length+1)^4 + 2*cs.length + 1)

def Ready (n r : ℕ) (t : Prepared V) :=
  0 < t.den ∧ t.den ≤ 2^bitBound n r ∧ t.cells.length ≤ cellCap n r ∧
  ∀ x ∈ t.cells, x.1.1.length ≤ r

omit [DecidableEq V] in
theorem prepare_spec (all : ∀ x, x ∈ vs) (p : Packet vs r) :
    Ready vs.length r (prepare p).1 ∧ (prepare p).2 ≤ buildCap vs.length r := by
  obtain ⟨eq,le⟩ := wordMeter_spec vs r
  simp only [prepare,eq]
  constructor
  · refine ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
      max_le (Nat.one_le_pow _ _ (by decide)) (Nat.le_of_lt_succ p.1.isLt),?_,?_⟩
    · simp only [List.length_zip]
      exact (min_le_left _ _).trans (columns_bound vs r)
    · intro t h
      exact (columns_spec all r t.1).mp (List.of_mem_zip h).1
  · unfold buildCap cellCap
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add le (Nat.mul_le_mul_right _ (words_bound vs r)))
      (Nat.mul_le_mul_left _ (columns_bound vs r))) _

theorem Ready.access {t : Prepared V} {n : ℕ} (ok : Ready n r t) (c : Col V) :
    (t.num c).1 ≤ t.den ∧ (t.num c).2 + 1 ≤ accessCap n r := by
  have cap := (probeCell_spec c t.cells ok.2.2.2).2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ok.2.2.1) _)
  exact ⟨min_le_left _ _,by simp only [Prepared.num,accessCap]; omega⟩

theorem prepare_eq (all : ∀ x, x ∈ vs) (p : Packet vs r) :
    (prepare p).1.rat = decode (bitBound vs.length r) (unpack p) := by
  funext c
  have ok := (prepare_spec all p).1
  have eq := (probeCell_spec c _ ok.2.2.2).1
  have le : max 1 p.1.val ≤ 2^bitBound vs.length r := ok.2.1
  simp only [Prepared.rat,Prepared.num,eq]
  simp only [prepare,(wordMeter_spec vs r).1,
    decode,unpack,getNum,min_eq_right le,columns]

#print axioms prepare_spec
#print axioms prepare_eq
#print axioms Ready.access
end CorrelationClustering.Astra.Exec
