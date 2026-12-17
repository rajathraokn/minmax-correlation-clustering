import CorrelationClustering.AstraBitFrame

namespace CorrelationClustering.Astra.Exec.Bits.Counter

def value : Tape → ℕ
  | [] => 0
  | false::t => 2*value t
  | true::t => 2*value t+1

def ones : Tape → ℕ
  | [] => 0
  | false::t => ones t
  | true::t => ones t+1

/-- Each increment visits only the low run of ones and the first zero.
Count the new head when the carry extends the word. -/
def inc : Tape → Tape × ℕ
  | [] => ([true],1)
  | false::t => (true::t,1)
  | true::t => let z := inc t; (false::z.1,z.2+1)

theorem inc_spec (s : Tape) :
    value (inc s).1 = value s+1 ∧ (inc s).2 + ones (inc s).1 = ones s+2 ∧
    (inc s).1.length ≤ s.length+1 := by
  induction s with
  | nil => decide
  | cons b s ih =>
    cases b
    · simp [inc,value,ones]
      omega
    · simp only [inc,value,ones,List.length_cons]
      omega

def count : ℕ → Tape → Tape × ℕ
  | 0, s => (s,0)
  | k+1, s =>
    let z := inc s
    let r := count k z.1
    (r.1,z.2+r.2)

theorem count_spec (k : ℕ) (s : Tape) :
    value (count k s).1 = value s+k ∧ (count k s).2 + ones (count k s).1 = ones s+2*k ∧
    (count k s).1.length ≤ s.length+k := by
  induction k generalizing s with
  | zero => simp [count]
  | succ k ih =>
    have := inc_spec s
    have next := ih (inc s).1
    simp only [count]
    omega

theorem count_bound (k : ℕ) :
    value (count k []).1 = k ∧ (count k []).2+(count k []).1.length ≤ 3*k := by
  have h := count_spec k []
  simp only [value,ones,List.length_nil,zero_add] at h
  omega

#print axioms count_spec
#print axioms count_bound
end CorrelationClustering.Astra.Exec.Bits.Counter
