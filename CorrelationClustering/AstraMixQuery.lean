import CorrelationClustering.AstraMixFold
import CorrelationClustering.AstraMixEdges

namespace CorrelationClustering.Astra.Exec.Mix
open LP Bits.Radial
variable {V : Type*} [DecidableEq V] {xs : List V} {n r s A : ℕ}

def query (read : Query V) (d : V → V → ℚ) (ps : List (Sym2 V)) (K : ℕ) :
    Query V := fun ⟨h,a,b,x,y⟩ =>
  let base := read (h,a,b,x,y)
  let extra := fold d (fun p => read (h ++ [p],a,b,x,y)) ps
  let total := field false base.1 extra.1
  let z := field true total.1 K
  (z.1,base.2+extra.2+total.2+z.2)

def Budget (read : Query V) (s A : ℕ) :=
  ∀ c : Col V, c.1.length ≤ s → (read c).2 ≤ A

theorem query_eq (read : Query V) (ps : List (Sym2 V)) (K : ℕ) (nd : ps.Nodup) :
    values (query read (distance (values read)) ps K) = update (values read) ps.toFinset K := by
  funext c
  obtain ⟨h,a,b,x,y⟩ := c
  change (query read _ _ _ _).1 = _
  simp only [query,field_eq,fold_eq _ _ _ nd,update]
  rfl

theorem query_cost (read : Query V) (safe : SafeState n r (s+1) (values read))
    (cost : Budget read (s+1) A) (qs : List V) (ne : qs.toFinset.Nonempty)
    (size : qs.toFinset.card ≤ n) (ps : List (Sym2 V)) (nd : ps.Nodup)
    (treeEq : ps.toFinset = tree (values read) qs) :
    Budget (query read (distance (values read)) ps qs.toFinset.card) s
      (A+ps.length*(A+3*unitCost (mixBits n r))+2*unitCost (mixBits n r)) := by
  rintro ⟨h,a,b,x,y⟩ len
  change h.length ≤ s at len
  let w := values read
  let get := fun p => read (h ++ [p],a,b,x,y)
  have short (p) : (h ++ [p] : History V).length ≤ s+1 := by simp [len]
  have sums := fun P hp => safe.2 qs ne size P hp h (by omega) a b x y
  have sub : ps.toFinset ⊆ tree w qs := by rw [treeEq]
  have fe := fold_cost safe (qs := qs) get (A := A)
    (fun p => cost (h ++ [p],a,b,x,y) (short p))
    (fun p => widen safe (h ++ [p],a,b,x,y) (short p))
    (fun P hp => (sums P hp).1) ps nd sub
  have t := sums ps.toFinset sub
  have eq := fold_eq w get ps nd
  change Width _ (∑ p ∈ ps.toFinset, (get p).1 / probability w p) ∧
    Width _ ((read (h,a,b,x,y)).1 + ∑ p ∈ ps.toFinset, (get p).1 / probability w p) at t
  rw [← eq] at t
  have u := widen safe (h,a,b,x,y) (Nat.le_succ_of_le len)
  have v := cost (h,a,b,x,y) (Nat.le_succ_of_le len)
  have add := field_cost false u t.1
  have width : Width (mixBits n r)
      (field false (read (h,a,b,x,y)).1 (fold (distance w) get ps).1).1 := by
    rw [field_eq]; exact t.2
  have div := field_cost true width (width_nat size)
  rw [two_mul,← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add v fe) add) div

#print axioms query_eq
#print axioms query_cost
end CorrelationClustering.Astra.Exec.Mix
