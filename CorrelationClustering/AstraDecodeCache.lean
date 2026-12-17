import CorrelationClustering.AstraJointCramer
import CorrelationClustering.AstraDecode

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ α : Type*} [DecidableEq κ] {xs : List κ}
variable {cmp : κ → κ → Bool × ℕ} {priceKey : ℕ}

/-- Sum the recorded charges of the stored results, including repeated keys. -/
@[noinline] def charged (ks : List κ) (d : α) (f : κ → α × ℕ) :=
  let t := ks.map fun j => (j,f j)
  (fun j => (Elim.read j (d,0) t).1,(t.map fun z => z.2.2).sum)

theorem charged_eq (all : ∀ j, j ∈ xs) (d : α) (f : κ → α × ℕ) :
    (charged xs d f).1 = fun j => (f j).1 :=
  congrArg (fun g : κ → α × ℕ => fun j => (g j).1) (Elim.store_eq all (d,0) f)

omit [DecidableEq κ] in
theorem sum_cap (f : κ → ℕ) {u : ℕ} (h : ∀ j, f j ≤ u) (ks : List κ) :
    (ks.map f).sum ≤ ks.length * u := by
  induction ks with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h j)

theorem charged_cost (ks : List κ) (d : α) (f : κ → α × ℕ) {u : ℕ} (h : ∀ j, (f j).2 ≤ u) :
    (charged ks d f).2 ≤ ks.length*u := by
  simp only [charged,List.map_map,Function.comp_def]
  exact sum_cap _ h ks

def decodeVector (cmp : κ → κ → Bool × ℕ) (ks : List κ) (b : ℕ) (P : Elim.Mat κ) (a : Cut.Vec κ) :=
  let t := priced ks cmp b P a
  let z := charged ks (0 : ℚ) fun j => decode (ratio (b+1) (t.1.2 j) t.1.1).1
  ((z.1,t.2+ks.length*scalarFee b),z.2)

theorem decodeVector_eq (ok : KeyCost cmp priceKey) (all : ∀ j, j ∈ xs) (b : ℕ) (P : Elim.Mat κ) (a : Cut.Vec κ) :
    (decodeVector cmp xs b P a).1 = vector xs b P a := by
  have len (f : κ → ℚ) : (Elim.store xs 0 f).2 = xs.length := by simp [Elim.store]
  simp only [decodeVector,priced_eq all ok,vector,charged_eq all,decode_eq,Elim.store_eq all,len]

variable [Fintype κ]

theorem decodeVector_cost (ok : KeyCost cmp priceKey) (all : ∀ j, j ∈ xs) (b : ℕ) (P : Elim.Mat κ) (a : Cut.Vec κ)
    (h : Elim.Systems xs b P a) (hv : ∀ j, Width b ((Elim.direction xs P a).1 j)) :
    (decodeVector cmp xs b P a).2 ≤ xs.length * scalarFee b := by
  simp only [decodeVector,priced_eq all ok,cramerWords_eq all h]
  apply charged_cost
  intro j
  have d := (det_from_trace all h.1).2
  have n := (det_from_trace all (h.2 j)).2
  have eq := hv j
  simp only [Elim.direction,Elim.store_eq all,Elim.determinant_eq all] at eq
  rw [(ratio_spec n d).1,div_eq_mul_inv,mul_comm]
  exact decode_cost eq

#print axioms charged_cost
#print axioms decodeVector_eq
#print axioms decodeVector_cost
end CorrelationClustering.Astra.Exec.Bits
