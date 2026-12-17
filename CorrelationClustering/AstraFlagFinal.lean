import CorrelationClustering.AstraFlagAttach

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def attachTable (xs : List (Fin n)) (U hit : Finset (Fin n)) (p : Fin n → Option (Fin n))
    (f : Fin n → Fin n) :=
  let read := attachRead xs U hit p f
  let rows := xs.map fun x => (x,(read x).1)
  let t := tabulate xs (splitProbe rows read) id
  (t.1,(xs.map fun x => (read x).2).sum + t.2)

def finalFee (m n v : ℕ) :=
  let a := attachFee m n v
  m*a + m*(a + m*((1+1*(2*v)) + v))

theorem attachTable_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (U hit : Finset (Fin n)) (p : Fin n → Option (Fin n)) (f : Fin n → Fin n) :
    (attachTable xs U hit p f).1 = (labelTable xs (attach U p f (· ∈ hit.image f))).1 ∧
    (attachTable xs U hit p f).2 ≤ finalFee xs.length n (vertexFee n) := by
  let read := attachRead xs U hit p f
  let key := attach U p f (· ∈ hit.image f)
  let rows := xs.map fun x => (x,(read x).1)
  have len (x) : (attachCode (key x)).1.length = 1 := by cases key x <;> rfl
  have step := splitProbe_spec xs read (fun v => attachCode (key v)) 1 _
    (attachRead_spec all U hit p f) len
  have c := Words.sum_le_length xs (fun x => (read x).2) _
    (fun x _ => (attachRead_spec all U hit p f x).2)
  obtain ⟨eq,d⟩ := tabulate_spec all (splitProbe rows read) id _ _ step
  exact ⟨eq.trans ((attachRep xs key).trans (labelTable_spec all key).1.symm),Nat.add_le_add c d⟩

#print axioms attachTable_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Reuse the indexed matrix probes and charge reattachment after the hit set is formed. -/
def flagFinal (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n))
    (u : ℕ) (p : Fin n → Option (Fin n)) (f : Fin n → Fin n) :=
  let hit := meterSelect xs U (fun a => meterAny xs S (fun b =>
    if b ∈ U then (false,0) else
    let r := get b a
    let z := test r.1 1 (4*u)
    (z.1.2,z.2+r.2)))
  attachTable xs U hit.1 p f

theorem flagFinal_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n)) (u : ℕ)
    (p : Fin n → Option (Fin n)) (f : Fin n → Fin n) :
    (flagFinal xs get S U u p f).1 = (indexedJoin xs get S U u p f).1.1 ∧
    (flagFinal xs get S U u p f).2 ≤ finalFee xs.length n (vertexFee n) := by
  unfold flagFinal indexedJoin
  exact attachTable_spec all U _ p f

#print axioms flagFinal_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem rowFilter (xs : List (Fin n)) (U : Finset (Fin n)) (cost : Fin n → ℕ) :
    ((enumerate xs U).map cost).sum ≤ (xs.map cost).sum := by
  unfold enumerate
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add le_rfl ih
    · exact ih.trans (Nat.le_add_left _ _)

#print axioms rowFilter
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem rowPrepay (xs : List (Fin n)) (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (tab : ChildTable n) :
    let rows := ps.map (fun p => flagMarks xs U p tab)
    let requests := enumerate xs U ++ xs ++ xs
    (rows.map Prod.snd).sum + (requests.map (fun v => (flagRow rows v).2)).sum ≤
      (flagCodes xs U ps tab).2 := by
  intro rows requests
  let cost := fun v => (flagRow rows v).2
  have le := rowFilter xs U cost
  change _ + (requests.map cost).sum ≤ (rows.map Prod.snd).sum + 3*(xs.map cost).sum
  rw [show requests = enumerate xs U ++ xs ++ xs from rfl,List.map_append,List.map_append,
    List.sum_append,List.sum_append]
  omega

#print axioms rowPrepay
end CorrelationClustering.Astra.Exec.Bits.Radial
