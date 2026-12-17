import CorrelationClustering.AstraRetainMarks

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainVertex (f : Fitted n (Fin n)) (x : Fin n) :=
  let t := wireLabel f.val some x
  (t.1.getD x,t.2)

theorem retainVertex_spec (f : Fitted n (Fin n)) (x : Fin n) :
    (retainVertex f x).1 = sourceValue f.val x ∧ (retainVertex f x).2 ≤ (n+2)^8 := by
  obtain ⟨eq,b⟩ := wireLabel_spec f.val some f.property x
  exact ⟨by simp only [retainVertex,eq]; rfl,b⟩

#print axioms retainVertex_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainTouch (xs : List (Fin n)) (hit : Finset (Fin n)) (f : Fitted n (Fin n)) (a : Fin n) :=
  anyScan (fun v =>
    let t := retainVertex f v
    (vertexTest t.1 a,t.2+vertexFee n)) (enumerate xs hit)

theorem retainTouch_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (hit : Finset (Fin n)) (f : Fitted n (Fin n)) (a : Fin n) :
    ((retainTouch xs hit f a).1 = true ↔ a ∈ hit.image (sourceValue f.val)) ∧
    (retainTouch xs hit f a).2 ≤ xs.length*((n+2)^8+vertexFee n) := by
  unfold retainTouch
  obtain ⟨h,c⟩ := anyScan_spec (fun v =>
    (vertexTest (retainVertex f v).1 a,(retainVertex f v).2+vertexFee n)) _ (enumerate xs hit)
    (fun v _ => Nat.add_le_add (retainVertex_spec f v).2 (le_refl _))
  refine ⟨?_,c.trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))⟩
  rw [h,any_enum all,decide_eq_true_eq]
  simp only [fun v => (retainVertex_spec f v).1,vertexTest_spec,Finset.mem_image]

#print axioms retainTouch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainAttachRead (xs : List (Fin n)) (U hit : Finset (Fin n)) (p : Fitted n (Option (Fin n)))
    (f : Fitted n (Fin n)) (x : Fin n) :=
  let a := retainVertex f x
  let t := retainTouch xs hit f a.1
  let i := wireLabel p.val id x
  let k := if maskBit U x ∧ ¬t.1 then Sum.inr a.1 else Sum.inl i.1
  (attachCode k,U.card*vertexFee n+a.2+t.2+i.2)

theorem retainAttachRead_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (U hit : Finset (Fin n)) (p : Fitted n (Option (Fin n))) (f : Fitted n (Fin n)) (x : Fin n) :
    (retainAttachRead xs U hit p f x).1 = attachCode (attach U (sourceValue p.val) (sourceValue f.val) (· ∈ hit.image (sourceValue f.val)) x) ∧
    (retainAttachRead xs U hit p f x).2 ≤ attachFee xs.length n (vertexFee n) := by
  obtain ⟨a,b⟩ := retainVertex_spec f x
  obtain ⟨i,c⟩ := wireLabel_spec p.val id p.property x
  obtain ⟨e,d⟩ := retainTouch_spec all hit f (sourceValue f.val x)
  simp only [retainAttachRead,a,i,e,maskBit_iff,attach,id_eq]
  exact ⟨trivial,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Ratio.size_bound all U)) b) d) c⟩

#print axioms retainAttachRead_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainAttach {xs : List (Fin n)} (nd : xs.Nodup) (U hit : Finset (Fin n)) (p : Fitted n (Option (Fin n)))
    (f : Fitted n (Fin n)) :=
  let read := retainAttachRead xs U hit p f
  let rows := xs.map fun x => (x,(read x).1)
  let t := fitTab nd (splitProbe rows read) id
  (t.1,(xs.map fun x => (read x).2).sum + t.2)

theorem retainAttach_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U hit : Finset (Fin n)) (p : Fitted n (Option (Fin n))) (f : Fitted n (Fin n)) :
    sourceValue (retainAttach nd U hit p f).1.val = (labelTable xs (attach U (sourceValue p.val) (sourceValue f.val) (· ∈ hit.image (sourceValue f.val)))).1 ∧
    (retainAttach nd U hit p f).2 ≤ finalFee xs.length n (vertexFee n) := by
  let read := retainAttachRead xs U hit p f
  let key := attach U (sourceValue p.val) (sourceValue f.val) (· ∈ hit.image (sourceValue f.val))
  let rows := xs.map fun x => (x,(read x).1)
  have len (x) : (attachCode (key x)).1.length = 1 := by cases key x <;> rfl
  have step := splitProbe_spec xs read (fun v => attachCode (key v)) 1 _
    (retainAttachRead_spec all U hit p f) len
  have c := Words.sum_le_length xs (fun x => (read x).2) _
    (fun x _ => (retainAttachRead_spec all U hit p f x).2)
  obtain ⟨eq,d⟩ := tabulate_spec all (splitProbe rows read) id _ _ step
  exact ⟨eq.trans ((attachRep xs key).trans (labelTable_spec all key).1.symm),Nat.add_le_add c d⟩

#print axioms retainAttach_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Reuse the indexed matrix probes and charge reattachment after the hit set is formed. -/
def retainFinal {xs : List (Fin n)} (nd : xs.Nodup) (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n))
    (u : ℕ) (p : Fitted n (Option (Fin n))) (f : Fitted n (Fin n)) :=
  let hit := meterSelect xs U (fun a => meterAny xs S (fun b =>
    if b ∈ U then (false,0) else
    let r := get b a
    let z := test r.1 1 (4*u)
    (z.1.2,z.2+r.2)))
  retainAttach nd U hit.1 p f

theorem retainFinal_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n)) (u : ℕ)
    (p : Fitted n (Option (Fin n))) (f : Fitted n (Fin n)) :
    sourceValue (retainFinal nd get S U u p f).1.val = (indexedJoin xs get S U u (sourceValue p.val) (sourceValue f.val)).1.1 ∧
    (retainFinal nd get S U u p f).2 ≤ finalFee xs.length n (vertexFee n) := by
  unfold retainFinal indexedJoin
  exact retainAttach_spec all nd U _ p f

#print axioms retainFinal_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
