import CorrelationClustering.AstraSourceRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Project payloads after a mask scan. Keys, first matches and scan work are unchanged. -/
theorem retainMask {A B : Type} (xs : List (Fin n)) (P : Finset (Fin n))
    (tab : List (Finset (Fin n) × A)) (f : A → B) :
    maskScan xs P (tab.map (fun p => (p.1,f p.2))) =
      ((maskScan xs P tab).1.map f,(maskScan xs P tab).2) := by
  induction tab with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨Q,a⟩ := p
    simp only [List.map_cons,maskScan,ih]
    split <;> rfl

#print axioms retainMask
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem retainSize {xs : List (Fin n)} (nd : xs.Nodup) : xs.length ≤ n := by
  have h := Finset.card_le_univ xs.toFinset
  simpa only [List.toFinset_card_of_nodup nd,Fintype.card_fin] using h

#print axioms retainSize
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

abbrev Fitted (n : ℕ) (A : Type) := {s : LabelSource n A // s.rows.length ≤ n}
abbrev Retained (n : ℕ) := Fitted n (Fin n) × ℕ
abbrev RetainTable (n : ℕ) := List (Finset (Fin n) × Retained n)

def retainView (a : Retained n) : Result (Fin n) := (sourceValue a.1.val,a.2)
def projectChildren (tab : RetainTable n) : ChildTable n :=
  tab.map (fun p => (p.1,retainView p.2))

/-- The mask scan returns a stored source. Even a cache hit is charged for its full store. -/
def retainChild (xs : List (Fin n)) (tab : RetainTable n) (P : Finset (Fin n)) (v : Fin n) :=
  let z := maskScan xs P tab
  match z.1 with
  | none => (v,z.2)
  | some a =>
    let t := wireLabel a.1.val some v
    (t.1.getD v,z.2+t.2)

theorem retainChild_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (tab : RetainTable n) (P : Finset (Fin n)) (v : Fin n) :
    (retainChild xs tab P v).1 = (childView (projectChildren tab) P).1 v ∧
    (retainChild xs tab P v).2 ≤ tab.length*maskCap xs.length + (n+2)^8 := by
  have e : (maskChild xs (projectChildren tab) P v).1 =
      (childView (projectChildren tab) P).1 v := (maskChild_spec all _ P v).1
  have b := (maskScan_spec all P tab).2
  rw [← e]
  simp only [retainChild,maskChild,projectChildren,retainMask]
  cases (maskScan xs P tab).1 with
  | none => exact ⟨rfl,b.trans (Nat.le_add_right _ _)⟩
  | some a =>
    obtain ⟨h,c⟩ := wireLabel_spec a.1.val some a.1.property v
    refine ⟨?_,Nat.add_le_add b c⟩
    simp only [Option.map_some,retainView,h,fun f => (tapeLabel_spec f v).1]

#print axioms retainChild_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
