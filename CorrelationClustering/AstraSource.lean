import CorrelationClustering.AstraEmit

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Retain the producer's actual rows, including its per-row construction costs. -/
structure LabelSource (n : ℕ) (A : Type) where
  rows : List (Fin n × A × ℕ)
  fallback : Fin n → A

variable {A : Type}

def sourceValue (s : LabelSource n A) (i : Fin n) :=
  (fetch (s.fallback i,0) i s.rows).1

def sourceRead (s : LabelSource n A) (i : Fin n) :=
  let p := vertexFetch (s.fallback i,0) i s.rows
  (p.1.1,p.2)

theorem sourceRead_spec (s : LabelSource n A) (i : Fin n) :
    (sourceRead s i).1 = sourceValue s i ∧
    (sourceRead s i).2 ≤ s.rows.length * vertexFee n := by
  obtain ⟨e,b⟩ := vertexFetch_spec (s.fallback i,0) i s.rows
  have q := congrArg Prod.fst e
  exact ⟨q,b⟩

#print axioms sourceRead_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sweepCap (n : ℕ) := n * (n * vertexFee n)

theorem sweepCap_le (n : ℕ) : sweepCap n ≤ (n+2)^8 := by
  have h : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold sweepCap vertexFee
  calc
    _ ≤ n*(n*(n+n+3)) := by gcongr
    _ ≤ _ := by ring_nf; omega

#print axioms sweepCap_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

variable {A : Type}

def sweepCost (s : LabelSource n A) :=
  ((List.finRange n).map (fun i => (sourceRead s i).2)).sum

theorem sweepCost_le (s : LabelSource n A) (h : s.rows.length ≤ n) :
    sweepCost s ≤ sweepCap n := by
  have b := Words.sum_le_length (List.finRange n) (fun i => (sourceRead s i).2)
    (n*vertexFee n) (fun i _ => (sourceRead_spec s i).2.trans (Nat.mul_le_mul_right _ h))
  rw [List.length_finRange] at b
  exact b

#print axioms sweepCost_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

variable {A : Type}

def sourceTab (xs : List (Fin n)) (f : Fin n → A × ℕ) (fallback : Fin n → A) :
    LabelSource n A × ℕ :=
  let rows := xs.map fun x => (x,f x)
  (⟨rows,fallback⟩,(rows.map (fun x => x.2.2)).sum)

def sourceView (t : LabelSource n A × ℕ) := (sourceValue t.1,t.2)

theorem sourceTab_spec (xs : List (Fin n)) (f : Fin n → A × ℕ) (fallback : Fin n → A) :
    sourceView (sourceTab xs f fallback) = tabulate xs f fallback ∧
    (sourceTab xs f fallback).1.rows.length = xs.length := by
  exact ⟨rfl,by simp [sourceTab]⟩

#print axioms sourceTab_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

variable {A : Type}

def storeSource (s : LabelSource n A) (code : A → Option (Fin n)) :=
  (storeLabels (fun i => code (sourceRead s i).1),sweepCost s)

theorem storeSource_spec (s : LabelSource n A) (code : A → Option (Fin n))
    (h : s.rows.length ≤ n) :
    (storeSource s code).1 = storeLabels (fun i => code (sourceValue s i)) ∧
    (storeSource s code).2 ≤ (n+2)^8 := by
  refine ⟨?_,(sweepCost_le s h).trans (sweepCap_le n)⟩
  simp only [storeSource,fun i => (sourceRead_spec s i).1]

#print axioms storeSource_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
