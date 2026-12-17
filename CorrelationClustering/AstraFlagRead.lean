import CorrelationClustering.AstraMarkWords
import CorrelationClustering.AstraCommands
import CorrelationClustering.AstraMeterRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def flagPair (a : Mark (Fin n)) := (a.bind Prod.fst,a.map Prod.snd)

def flagDecode (i v : Option (Fin n)) : Mark (Fin n) := v.map fun x => (i,x)

theorem flagDecode_pair (a : Mark (Fin n)) :
    flagDecode (flagPair a).1 (flagPair a).2 = a := by
  cases a <;> rfl

#print axioms flagDecode_pair
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def chargedLabel (lab : Fin n → Option (Fin n)) (x : Fin n) :=
  let t := tapeLabel lab x
  (t.1,t.2+labelCommands lab x)

theorem chargedLabel_spec (lab : Fin n → Option (Fin n)) (x : Fin n) :
    (chargedLabel lab x).1 = lab x ∧ (chargedLabel lab x).2 ≤ (n+2)^8 := by
  exact ⟨(tapeLabel_spec lab x).1,labelCommands_le lab x⟩

#print axioms chargedLabel_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def pairFee (m : ℕ) := (m+2)^8 + (m+2)^8

/-- Two simulated label tapes. The second column distinguishes a present
key with no center from an absent key. -/
def flagRead (f : Fin n → Mark (Fin n)) (x : Fin n) :=
  let i := chargedLabel (fun v => (flagPair (f v)).1) x
  let j := chargedLabel (fun v => (flagPair (f v)).2) x
  (flagDecode i.1 j.1,i.2+j.2)

theorem flagRead_spec (f : Fin n → Mark (Fin n)) (x : Fin n) :
    (flagRead f x).1 = f x ∧ (flagRead f x).2 ≤ pairFee n := by
  obtain ⟨i,p⟩ := chargedLabel_spec (fun v => (flagPair (f v)).1) x
  obtain ⟨j,q⟩ := chargedLabel_spec (fun v => (flagPair (f v)).2) x
  refine ⟨?_,Nat.add_le_add p q⟩
  simp only [flagRead,i,j,flagDecode_pair]

#print axioms flagRead_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

abbrev MarkKey (n : ℕ) := Option (Fin n) × Fin n

def flagKey (f : Fin n → MarkKey n) (x : Fin n) :=
  let t := flagRead (fun v => some (f v)) x
  (t.1.getD (none,x),t.2)

theorem flagKey_spec (f : Fin n → MarkKey n) (x : Fin n) :
    (flagKey f x).1 = f x ∧ (flagKey f x).2 ≤ pairFee n := by
  obtain ⟨e,b⟩ := flagRead_spec (fun v => some (f v)) x
  exact ⟨by simp only [flagKey,e]; rfl,b⟩

#print axioms flagKey_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def flagCompare (f : Fin n → MarkKey n) (a : MarkKey n) (x : Fin n) :=
  let t := flagKey f x
  let q := Words.keyTest t.1 a
  (q.1,t.2+q.2)

theorem flagCompare_spec (f : Fin n → MarkKey n) (a : MarkKey n) (x : Fin n) :
    ((flagCompare f a x).1 = true ↔ f x = a) ∧
    (flagCompare f a x).2 ≤ pairFee n + 2*vertexFee n := by
  obtain ⟨e,p⟩ := flagKey_spec f x
  refine ⟨?_,Nat.add_le_add p (keyTest_priced _ a).2⟩
  simp only [flagCompare,e,(keyTest_priced (f x) a).1]

#print axioms flagCompare_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def flagFee (m : ℕ) := pairFee m + m*(pairFee m + 2*(m+m+3))

def flagCell (xs : List (Fin n)) (S : Finset (Fin n)) (f : Fin n → MarkKey n) (v : Fin n) :=
  let t := flagKey f v
  let a := anyScan (flagCompare f t.1) (enumerate xs S)
  (if a.1 then some t.1 else none,t.2+a.2)

theorem flagCell_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (S : Finset (Fin n)) (f : Fin n → MarkKey n) (v : Fin n) :
    (flagCell xs S f v).1 = (if ∃ c ∈ S, f c = f v then some (f v) else none) ∧
    (flagCell xs S f v).2 ≤ flagFee xs.length := by
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have hs : n.size ≤ xs.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  obtain ⟨e,b⟩ := flagKey_spec f v
  obtain ⟨h,c⟩ := anyScan_spec (flagCompare f (f v)) _ (enumerate xs S)
    (fun x _ => (flagCompare_spec f (f v) x).2)
  have ex : (anyScan (flagCompare f (f v)) (enumerate xs S)).1 = true ↔ ∃ x ∈ S, f x = f v := by
    rw [h,any_enum all,decide_eq_true_eq]
    simp only [(flagCompare_spec f (f v) _).1]
  simp only [flagCell,e,ex]
  refine ⟨trivial,(Nat.add_le_add b c).trans ?_⟩
  have len : (enumerate xs S).length ≤ xs.length := List.length_filter_le _ _
  unfold flagFee pairFee vertexFee
  gcongr

#print axioms flagCell_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
