import CorrelationClustering.AstraPackedIndex

namespace CorrelationClustering.Astra.Exec
open LP Bits
variable {V : Type*} [DecidableEq V] {n r : ℕ} {xs : List V}

def RawBound (p : Prepared V) (w : ℕ) := ∀ t ∈ p.cells, t.2 < 2^w

omit [DecidableEq V] in
theorem prepare_raw (p : Packet xs r) : RawBound (prepare p).1 (laneBits xs.length r) := by
  intro t ht
  obtain ⟨x,_,e⟩ := List.mem_map.mp (List.of_mem_zip ht).2
  have grow : bitBound xs.length r < laneBits xs.length r := by
    unfold laneBits
    exact Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.succ_pos (xs.length+3)) (Nat.succ_pos xs.length))
  rw [← e]
  exact (Nat.le_of_lt_succ x.isLt).trans_lt (Nat.pow_lt_pow_right (by decide) grow)

theorem probe_raw (c : Col V) (ts : Cells V) {w : ℕ}
    (h : ∀ t ∈ ts, t.2 < 2^w) : (probeCell c ts).1 < 2^w := by
  induction ts with
  | nil => simp [probeCell]
  | cons t ts ih =>
    obtain ⟨i,u⟩ := t
    rw [probeCell]
    split
    · exact h _ List.mem_cons_self
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

namespace Prepared

def paidNum (p : Prepared V) (k : ℕ) (c : Col V) :=
  let z := probeCell c p.cells
  (if compareLE k z.1 p.den 0 then z.1 else p.den,z.2+k+1)

theorem paidNum_spec (p : Prepared V) (ok : Ready n r p) (raw : RawBound p (laneBits n r))
    (c : Col V) :
    let k := laneBits n r
    (p.paidNum k c).1 = (p.num c).1 ∧ (p.paidNum k c).2 ≤ accessCap n r+2+k := by
  have grow : bitBound n r < laneBits n r := by
    unfold laneBits
    exact Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.succ_pos (n+3)) (Nat.succ_pos n))
  have den := ok.2.1.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) grow)
  have pay := (ok.access c).2
  simp only [paidNum,num,compare_spec _ _ _ 0 (probe_raw c _ raw) den (by decide),add_zero,
    decide_eq_true_eq] at *
  split <;> omega

def paidInputs (p : Prepared V) (k : ℕ) (ts : List (ℤ × Col V)) :=
  let t := ts.map fun z => (z.1,p.paidNum k z.2)
  (t.map fun z => (z.1,z.2.1),(t.map fun z => z.2.2).sum)

theorem paidInputs_spec (p : Prepared V) (ok : Ready n r p) (raw : RawBound p (laneBits n r))
    (ts : List (ℤ × Col V)) :
    let k := laneBits n r
    (p.paidInputs k ts).1 = ts.map (fun t => (t.1,(p.num t.2).1)) ∧
    (p.paidInputs k ts).2 ≤ ts.length*(accessCap n r+2+k) := by
  simp only [paidInputs,List.map_map,Function.comp_def,(p.paidNum_spec ok raw _).1]
  exact ⟨trivial,sum_cap _ (fun j => (p.paidNum_spec ok raw j.2).2) ts⟩

/-- Probe each numerator once and pass the retained digits to the binary sum. -/
def paidVerify (p : Prepared V) (k : ℕ) : List (Row V) → Bool × ℕ
  | [] => (true,0)
  | row::rs =>
    let t := p.paidInputs k row.terms
    let z := splitSum k ((-row.bound,p.den)::t.1)
    let rest := p.paidVerify k rs
    (compareLE k z.1 z.2.1 0 && rest.1,z.2.2+k+t.2+rest.2)

theorem paidVerify_spec (p : Prepared V) (ok : Ready n r p) (raw : RawBound p (laneBits n r))
    (rs : List (Row V)) :
    let k := laneBits n r
    (p.paidVerify k rs).1 = (p.binary k rs).1 ∧
    (p.paidVerify k rs).2 ≤ (p.binary k rs).2 + entries rs*(accessCap n r+2+k) := by
  induction rs with
  | nil => simp [paidVerify,binary,entries]
  | cons row rs ih =>
    obtain ⟨eq,cost⟩ := p.paidInputs_spec ok raw row.terms
    have len : entries (row::rs) = (row.terms.length+1)+entries rs := by simp [entries]
    simp only [paidVerify,binary,binaryRow,inputs,eq,ih.1,len,add_mul,one_mul]
    have tail := ih.2
    exact ⟨trivial,by omega⟩

#print axioms paidNum_spec
#print axioms paidVerify_spec
end Prepared
end CorrelationClustering.Astra.Exec
