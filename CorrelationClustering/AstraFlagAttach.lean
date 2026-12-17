import CorrelationClustering.AstraFlagJoin

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def attachCode : Option (Fin n) ⊕ Fin n → SplitCode n
  | .inl p => ([none],p)
  | .inr x => ([some (none,x)],none)

theorem attachCode_injective : Function.Injective (attachCode (n := n)) := by
  intro x y
  cases x <;> cases y <;> simp [attachCode]

#print axioms attachCode_injective
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem attachRep (xs : List (Fin n)) (k : Fin n → Option (Fin n) ⊕ Fin n) :
    rep xs (fun x => attachCode (k x)) = rep xs k := by
  funext v
  simp only [rep,attachCode_injective.eq_iff]

#print axioms attachRep
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def chargedVertex (f : Fin n → Fin n) (x : Fin n) :=
  let t := chargedLabel (fun i => some (f i)) x
  (t.1.getD x,t.2)

theorem chargedVertex_spec (f : Fin n → Fin n) (x : Fin n) :
    (chargedVertex f x).1 = f x ∧ (chargedVertex f x).2 ≤ (n+2)^8 := by
  obtain ⟨eq,b⟩ := chargedLabel_spec (fun i => some (f i)) x
  exact ⟨by simp only [chargedVertex,eq]; rfl,b⟩

#print axioms chargedVertex_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def touchScan (xs : List (Fin n)) (hit : Finset (Fin n)) (f : Fin n → Fin n) (a : Fin n) :=
  anyScan (fun v =>
    let t := chargedVertex f v
    (vertexTest t.1 a,t.2+vertexFee n)) (enumerate xs hit)

theorem touchScan_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (hit : Finset (Fin n)) (f : Fin n → Fin n) (a : Fin n) :
    ((touchScan xs hit f a).1 = true ↔ a ∈ hit.image f) ∧
    (touchScan xs hit f a).2 ≤ xs.length*((n+2)^8+vertexFee n) := by
  unfold touchScan
  obtain ⟨h,c⟩ := anyScan_spec (fun v =>
    (vertexTest (chargedVertex f v).1 a,(chargedVertex f v).2+vertexFee n)) _ (enumerate xs hit)
    (fun v _ => Nat.add_le_add (chargedVertex_spec f v).2 (le_refl _))
  refine ⟨?_,c.trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))⟩
  rw [h,any_enum all,decide_eq_true_eq]
  simp only [fun v => (chargedVertex_spec f v).1,vertexTest_spec,Finset.mem_image]

#print axioms touchScan_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def attachFee (m n v : ℕ) := m*v + (n+2)^8 + m*((n+2)^8+v) + (n+2)^8

def attachRead (xs : List (Fin n)) (U hit : Finset (Fin n)) (p : Fin n → Option (Fin n))
    (f : Fin n → Fin n) (x : Fin n) :=
  let a := chargedVertex f x
  let t := touchScan xs hit f a.1
  let i := chargedLabel p x
  let k := if maskBit U x ∧ ¬t.1 then Sum.inr a.1 else Sum.inl i.1
  (attachCode k,U.card*vertexFee n+a.2+t.2+i.2)

theorem attachRead_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (U hit : Finset (Fin n)) (p : Fin n → Option (Fin n)) (f : Fin n → Fin n) (x : Fin n) :
    (attachRead xs U hit p f x).1 = attachCode (attach U p f (· ∈ hit.image f) x) ∧
    (attachRead xs U hit p f x).2 ≤ attachFee xs.length n (vertexFee n) := by
  obtain ⟨a,b⟩ := chargedVertex_spec f x
  obtain ⟨i,c⟩ := chargedLabel_spec p x
  obtain ⟨e,d⟩ := touchScan_spec all hit f (f x)
  simp only [attachRead,a,i,e,maskBit_iff,attach]
  exact ⟨trivial,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Ratio.size_bound all U)) b) d) c⟩

#print axioms attachRead_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
