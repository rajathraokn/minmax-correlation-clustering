import CorrelationClustering.AstraRetainMarks

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

abbrev RetainResume (n : ℕ) :=
  Finset (Fin n) → List (Fin n) → Finset (Sym2 (Fin n)) → Retained n

def retainBranch (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S Q : Finset (Fin n)) (next : RetainResume n) :=
  if 1 < Q.card then
    let t := tapeTree xs get Q
    let z := next S (enumerate xs Q) t.1
    (z.1,t.2+treeCommands xs get Q,z.2)
  else (⟨sourceHead xs,Nat.zero_le _⟩,0,0)

theorem retainBranch_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (S Q : Finset (Fin n)) {next : RetainResume n} {old : Resume (Fin n)}
    (h : ∀ A qs tree, sourceValue (next A qs tree).1.val = (old A qs tree).1) :
    let b := retainBranch xs get S Q next
    sourceValue b.1.val = (indexedBranch xs get S Q old).1.1.1 ∧ b.2.1 ≤ (xs.length+2)^12 ∧
    b.2.2 = if 1 < Q.card then (next S (enumerate xs Q) (layerTree xs get Q)).2 else 0 := by
  obtain ⟨eq,_,_⟩ := tapeTree_spec all get Q
  unfold retainBranch indexedBranch
  split
  · simp only [eq,h]
    exact ⟨rfl,treeCommands_le all get Q,trivial⟩
  · exact ⟨(sourceHead_spec xs).1,Nat.zero_le _,rfl⟩

#print axioms retainBranch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainRead (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n)))
    (g : Fitted n (Fin n)) (v : Fin n) :=
  let a := f v
  let t := codeTest a b
  if t.1 then
    let h := wireLabel g.val some v
    ((a,h.1),t.2+h.2)
  else ((a,none),t.2)

theorem retainRead_spec (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n)))
    (g : Fitted n (Fin n)) (v : Fin n) :
    (retainRead f b g v).1 = splitKey f b (sourceValue g.val) v ∧
    (retainRead f b g v).2 ≤ codeFee n b.length + (n+2)^8 := by
  obtain ⟨t,c⟩ := codeTest_spec (f v) b
  obtain ⟨e,h⟩ := wireLabel_spec g.val some g.property v
  simp only [retainRead,splitKey,t,e]
  split
  · exact ⟨rfl,Nat.add_le_add c h⟩
  · exact ⟨rfl,c.trans (Nat.le_add_right _ _)⟩

#print axioms retainRead_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainSplit {xs : List (Fin n)} (nd : xs.Nodup) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fitted n (Fin n)) :=
  let read := retainRead f b g
  let rows := xs.map fun x => (x,(read x).1)
  let t := fitTab nd (splitProbe rows read) id
  (t.1,(xs.map fun x => (read x).2).sum + t.2)

theorem retainSplit_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (g : Fitted n (Fin n))
    (len : ∀ v, (f v).length = b.length) :
    sourceValue (retainSplit nd f b g).1.val = (labelTable xs (splitKey f b (sourceValue g.val))).1 ∧
    (retainSplit nd f b g).2 ≤ splitFee xs.length n b.length := by
  let read := retainRead f b g
  let rows := xs.map fun x => (x,(read x).1)
  have step := splitProbe_spec xs read (splitKey f b (sourceValue g.val)) b.length _ (retainRead_spec f b g) len
  have c := Words.sum_le_length xs (fun x => (read x).2) _
    (fun x _ => (retainRead_spec f b g x).2)
  obtain ⟨eq,d⟩ := tabulate_spec all (splitProbe rows read) id _ _ step
  exact ⟨eq.trans (labelTable_spec all _).1.symm,Nat.add_le_add c d⟩

#print axioms retainSplit_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
