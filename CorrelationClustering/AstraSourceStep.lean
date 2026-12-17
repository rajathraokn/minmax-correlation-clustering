import CorrelationClustering.AstraSource

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceAttach (xs : List (Fin n)) (U hit : Finset (Fin n)) (p : Fin n → Option (Fin n))
    (f : Fin n → Fin n) :=
  let read := attachRead xs U hit p f
  let rows := xs.map fun x => (x,(read x).1)
  let t := sourceTab xs (splitProbe rows read) id
  (t.1,(xs.map fun x => (read x).2).sum + t.2)

def sourceFinal (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n))
    (u : ℕ) (p : Fin n → Option (Fin n)) (f : Fin n → Fin n) :=
  let hit := meterSelect xs U (fun a => meterAny xs S (fun b =>
    if b ∈ U then (false,0) else
    let r := get b a
    let z := test r.1 1 (4*u)
    (z.1.2,z.2+r.2)))
  sourceAttach xs U hit.1 p f

theorem sourceFinal_spec (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S U : Finset (Fin n)) (u : ℕ) (p : Fin n → Option (Fin n)) (f : Fin n → Fin n) :
    let a := sourceFinal xs get S U u p f
    sourceView a = flagFinal xs get S U u p f ∧ a.1.rows.length = xs.length := by
  exact ⟨rfl,by simp only [sourceFinal,sourceAttach,sourceTab,List.length_map]⟩

#print axioms sourceFinal_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceLayer (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (f : Finset (Fin n) → Result (Fin n))
    (next : Resume (Fin n)) :=
  let grid := (indexedGrid xs get S m u L k M).1.1.1
  let tab := flagCache xs grid.1.2 grid.2 f
  let a := heavyScan xs grid.1.2 tab.1 (blank grid.2)
  let H := a.1
  let Q := (indexedPack xs get u (enumerate xs H)).1.1
  let b := chargedBranch xs get H Q next
  let lab := splitTable xs tab.1 (blank grid.2) b.1
  let z := sourceFinal xs get S grid.1.2 u grid.1.1 lab.1
  (z.1,tab.2.1+b.2.1+a.2+lab.2+z.2+tab.2.2+b.2.2)

theorem sourceLayer_spec (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (f : Finset (Fin n) → Result (Fin n))
    (next : Resume (Fin n)) :
    let a := sourceLayer xs get S m u L k M f next
    sourceView a = flagLayer xs get S m u L k M f next ∧ a.1.rows.length = xs.length := by
  exact ⟨rfl,(sourceFinal_spec _ _ _ _ _ _ _).2⟩

#print axioms sourceLayer_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Retain only the root result. The ordinary callbacks are used once as in flagLayer. -/
def sourceExecute (xs : List (Fin n)) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → LabelSource n (Fin n) × ℕ
  | 0, _, _, _, _ => (⟨[],id⟩,0)
  | r+1, S, K, Z, w =>
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let d := fun i j => (get i j).1
    let M := (thresholdWord B Z r).1
    sourceLayer xs get S m p.1 p.2.1 k M
      (fun P => meterExecute (flagMeter n) xs B k r P p.2.1 p.2.1 w)
      (fun A qs tree =>
        let l := qs.toFinset.card
        meterExecute (flagMeter n) xs B k r A l p.2.2 (Mix.prepare xs w d tree l).1)

theorem sourceExecute_spec (xs : List (Fin n)) (B k s : ℕ)
    (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    let a := sourceExecute xs B k s S K Z w
    sourceView a = meterExecute (flagMeter n) xs B k s S K Z w ∧
    a.1.rows.length ≤ xs.length := by
  cases s with
  | zero => rw [sourceExecute,meterExecute]; exact ⟨rfl,Nat.zero_le _⟩
  | succ r =>
    rw [sourceExecute,meterExecute]
    exact ⟨rfl,(sourceLayer_spec _ _ _ _ _ _ _ _ _ _).2.le⟩

#print axioms sourceExecute_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
