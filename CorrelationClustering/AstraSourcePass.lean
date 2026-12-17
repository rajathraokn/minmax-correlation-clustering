import CorrelationClustering.AstraSource

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

variable {A : Type}

theorem sourceMemo_fetch (rows : List (Fin n × A × ℕ)) (x : Fin n) (a : A) :
    (fetch (a,0) x rows).1 = fetch a x (rows.map (fun r => (r.1,r.2.1))) := by
  induction rows with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨y,z⟩ := p
    by_cases h : y = x <;> simp [fetch,h,ih]

#print axioms sourceMemo_fetch
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

abbrev CenterSource (n m : ℕ) :=
  {s : LabelSource n (Option (Fin n)) // s.rows.length = m}

def sourceLabels (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (cs : List (Fin n)) (j L : ℕ) : CenterSource n xs.length × ℕ :=
  let t := sourceTab xs (fun x => meterFirst (probeAt get j L x) cs) (fun _ => none)
  (⟨t.1,by simp [t,sourceTab]⟩,t.2)

theorem sourceLabels_spec (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (cs : List (Fin n)) (j L : ℕ) :
    let a := sourceLabels xs get cs j L
    (sourceValue a.1.val,a.2) = indexedLabels xs get cs j L := by
  refine Prod.ext ?_ rfl
  funext x
  exact sourceMemo_fetch _ x none

#print axioms sourceLabels_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

abbrev SourcePass (n m : ℕ) := CenterSource n m × Finset (Fin n)

def viewPass {m : ℕ} (p : SourcePass n m) : Pass (Fin n) :=
  (sourceValue p.1.val,p.2)

def viewWork {A B : Type} (f : A → B) (a : ((A × ℕ) × ℕ) × ℕ) :=
  (((f a.1.1.1,a.1.1.2),a.1.2),a.2)

def sourcePartition (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (points : List (Fin n)) (T : Finset (Fin n))
    (r L p q : ℕ) :=
  let U := points.toFinset
  let a := meterScan (indexedScore xs get U T L p q) (ticks r)
  let j := a.1.1.1.getD 0
  let w := indexedWindow xs get U j L
  let b := Ratio.order xs w.1.1 w.1.2 points.length points T
  let cs := b.1
  let labels := sourceLabels xs get cs.1 j L
  let good := T.filter (fun x => fails (w.1.1 x) (w.1.2 x) cs.1 = 0)
  let accesses := a.1.1.2 * (T.card * (2*U.card)) + xs.length * (2*U.card + cs.1.length)
  ((((labels.1,good),accesses + cs.2),a.1.2+b.2),a.2+w.2+labels.2)

theorem sourcePartition_spec (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (points : List (Fin n)) (T : Finset (Fin n)) (r L p q : ℕ) :
    viewWork viewPass (sourcePartition xs get points T r L p q) =
      indexedPartition xs get points T r L p q := by
  have e (cs : List (Fin n)) (j : ℕ) := sourceLabels_spec xs get cs j L
  simp only [sourcePartition,indexedPartition,viewWork,viewPass,← e]

#print axioms sourcePartition_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
