import CorrelationClustering.AstraBlockSource

namespace CorrelationClustering.Astra.Exec
open LP Face Bits
variable {n : ℕ}

def writeBlock : Writer (Read.Block n) :=
  writePair (writeList writeRow) (writeList writeCol)

theorem writeBlock_spec : Writes (Read.encode (n := n)) writeBlock :=
  writes_row.list.pair writes_col.list

def budgetSource (G : SignedGraph (Fin n)) (r B : ℕ) : Read.Block n :=
  let xs := List.finRange n
  (rows xs G.pos G.neg B r,columns xs r)

/-- Generate the rows and enumerate the four vertex loops for each history.
Reserve 16 visits per padded quadruple for intermediate list traversals. -/
def issue (G : SignedGraph (Fin n)) (r B : ℕ) :=
  let xs := List.finRange n
  let rs := generate xs G.pos G.neg B r
  let hs := wordMeter xs r
  let cs := hs.1.flatMap fun h => xs.flatMap fun a => xs.flatMap fun b =>
    xs.flatMap fun c => xs.map fun d => (h,a,b,c,d)
  let t := writeBlock (rs.1,cs) []
  (t.1,t.2+(rs.2+hs.2+hs.1.length*(n+1)^4*16+1))

def issueCap (n r : ℕ) :=
  genCap n r + (r+1)*(n^2+1)^r + (n^2+1)^r*(n+1)^4*16+1

theorem issue_spec (G : SignedGraph (Fin n)) (r B : ℕ) :
    let s := Read.encode (budgetSource G r B)
    (issue G r B).1 = s ∧ (issue G r B).2 ≤ 2*s.length+issueCap n r := by
  let xs := List.finRange n
  obtain ⟨eq,price⟩ := writeBlock_spec (budgetSource G r B) []
  obtain ⟨a,u⟩ := generate_spec xs G.pos G.neg B r
  obtain ⟨b,v⟩ := wordMeter_spec xs r
  have t := words_bound xs r
  have len : xs.length = n := List.length_finRange
  rw [len] at u v t
  rw [List.append_nil] at eq
  unfold xs at a b
  simp only [issue,a,b]
  exact ⟨eq,Nat.add_le_add price (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add u v) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ t))) _)⟩

#print axioms issue_spec
end CorrelationClustering.Astra.Exec
