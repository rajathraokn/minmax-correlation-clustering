import CorrelationClustering.AstraBoxPolicy

namespace CorrelationClustering.Astra.UnitBox

/-- Each row carries an identifier, one coefficient vector and one bound. -/
abbrev KeyRow (n : ℕ) := ℕ × (Fin n → ℤ) × ℤ
abbrev IndexedRow (n : ℕ) := List ℕ × (Fin n → ℤ) × ℤ

def keySlots {n : ℕ} (xs : List (KeyRow n)) (k : ℕ) :=
  (List.range xs.length).filter fun j => decide ((xs[j]?).map Prod.fst = some k)

def keyExpansion {n : ℕ} (xs : List (KeyRow n)) : List (IndexedRow n) :=
  xs.map (fun x => ([],x.2)) ++ xs.map (fun x => (keySlots xs x.1,x.2))

def policyRows (p : Policy) : List (IndexedRow p.base.cols) :=
  List.ofFn fun i => (p.slots i,(fun j => p.base.coeff i j),p.base.rhs i)

structure KeyInput where
  plan : Policy
  data : List (KeyRow plan.base.cols)
  agree : policyRows plan = keyExpansion data

theorem key_count (q : KeyInput) : q.plan.base.rows = q.data.length + q.data.length := by
  have h := congrArg List.length q.agree
  simpa only [policyRows,List.length_ofFn,keyExpansion,List.length_append,List.length_map] using h

#print axioms key_count
end CorrelationClustering.Astra.UnitBox
