import CorrelationClustering.AstraSourceStep
import CorrelationClustering.AstraSourceJobs

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceSplit (xs : List (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) :=
  let read := splitRead f b g
  let rows := xs.map fun x => (x,(read x).1)
  let t := sourceTab xs (splitProbe rows read) id
  (t.1,(xs.map fun x => (read x).2).sum + t.2)

theorem sourceSplit_spec (xs : List (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) :
    let a := sourceSplit xs f b g
    sourceView a = splitTable xs f b g ∧ a.1.rows.length = xs.length := by
  exact ⟨rfl,by simp only [sourceSplit,sourceTab,List.length_map]⟩

#print axioms sourceSplit_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- No recursive call or search is needed when all keys are equal. -/
def sourceHead (xs : List (Fin n)) : LabelSource n (Fin n) :=
  ⟨[],fun v => xs.head?.getD v⟩

theorem sourceHead_spec (xs : List (Fin n)) :
    sourceValue (sourceHead xs) = rep xs (fun _ => ()) ∧
    ∀ x, (sourceRead (sourceHead xs) x).2 = 0 := by
  cases xs <;> exact ⟨rfl,fun _ => rfl⟩

#print axioms sourceHead_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

abbrev SourceResume (n : ℕ) :=
  Finset (Fin n) → List (Fin n) → Finset (Sym2 (Fin n)) → LabelSource n (Fin n) × ℕ

def sourceBranch (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S Q : Finset (Fin n)) (next : SourceResume n) :=
  if 1 < Q.card then
    let t := tapeTree xs get Q
    let z := next S (enumerate xs Q) t.1
    (z.1,t.2+treeCommands xs get Q,z.2)
  else (sourceHead xs,0,0)

theorem sourceBranch_spec (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S Q : Finset (Fin n)) (next : SourceResume n) (old : Resume (Fin n))
    (h : ∀ A qs tree, sourceView (next A qs tree) = old A qs tree ∧
      (next A qs tree).1.rows.length ≤ xs.length) :
    let a := sourceBranch xs get S Q next
    (sourceValue a.1,a.2) = chargedBranch xs get S Q old ∧ a.1.rows.length ≤ xs.length := by
  by_cases b : 1 < Q.card
  · simp only [sourceBranch,chargedBranch,b,if_true,← fun A qs t => (h A qs t).1]
    exact ⟨rfl,(h _ _ _).2⟩
  · simp only [sourceBranch,chargedBranch,b,if_false,(sourceHead_spec xs).1]
    exact ⟨trivial,Nat.zero_le _⟩

#print axioms sourceBranch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceKeys (xs : List (Fin n)) (U : Finset (Fin n)) (p : Pass (Fin n))
    (tab : ChildTable n) :=
  sourceTab xs (chargedEntry xs U p tab) (fun v => (none,v))

def sourceMarks (xs : List (Fin n)) (U : Finset (Fin n)) (p : Pass (Fin n))
    (tab : ChildTable n) :=
  let keys := sourceKeys xs U p tab
  let flags := sourceTab xs (flagCell xs p.2 (sourceValue keys.1)) (fun _ => none)
  (flags.1,keys.2+flags.2)

theorem sourceMarks_spec (xs : List (Fin n)) (U : Finset (Fin n))
    (p : Pass (Fin n)) (tab : ChildTable n) :
    sourceView (sourceMarks xs U p tab) = flagMarks xs U p tab ∧
    (sourceKeys xs U p tab).1.rows.length = xs.length ∧
    (sourceMarks xs U p tab).1.rows.length = xs.length := by
  exact ⟨rfl,by simp only [sourceMarks,sourceKeys,sourceTab,List.length_map,and_self]⟩

#print axioms sourceMarks_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

variable {A : Type}

/-- Both the key table and the optional marks use two complete stores. -/
def sourcePair (s : LabelSource n A) (f : A → Mark (Fin n)) (v : Fin n) :=
  let a := sourcedLabel s (fun t => (flagPair (f t)).1) v
  let b := sourcedLabel s (fun t => (flagPair (f t)).2) v
  (flagDecode a.1 b.1,a.2+b.2)

theorem sourcePair_spec (s : LabelSource n A) (f : A → Mark (Fin n)) (v : Fin n)
    (h : s.rows.length ≤ n) :
    (sourcePair s f v).1 = f (sourceValue s v) ∧ (sourcePair s f v).2 ≤ pairFee n := by
  obtain ⟨a,_,ca⟩ := sourcedLabel_spec s (fun t => (flagPair (f t)).1) h v
  obtain ⟨b,_,cb⟩ := sourcedLabel_spec s (fun t => (flagPair (f t)).2) h v
  refine ⟨?_,Nat.add_le_add ca cb⟩
  simp only [sourcePair,a,b,flagDecode_pair]

#print axioms sourcePair_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
