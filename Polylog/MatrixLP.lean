import Polylog.Sparse

/-! A finite rational matrix for any sparse row list. Columns are
exactly the variables mentioned in the rows. No bound on a vertex
type or on the global address space is needed at this step. -/
namespace Polylog.Shared.LP
open Finset
variable {V : Type} [DecidableEq V]

def columns (L : Rows V) := (L.flatMap fun r => r.terms.map Prod.snd).toFinset

def coefficient (v : Var V) (l : List (ℚ × Var V)) :=
  (l.map fun a => if a.2 = v then a.1 else 0).sum

theorem collect_linear (z : Memory V) (T : Finset (Var V)) (l : List (ℚ × Var V))
    (sub : ∀ a ∈ l, a.2 ∈ T) :
    (l.map fun a => a.1*read z a.2).sum = ∑ v ∈ T, coefficient v l*read z v := by
  induction l with
  | nil => simp [coefficient]
  | cons a l ih =>
    have h := ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))
    have m := sub a (List.mem_cons_self ..)
    have step (v) : coefficient v (a::l) = (if a.2 = v then a.1 else 0)+coefficient v l :=
      by simp [coefficient]
    simp only [List.map_cons,List.sum_cons,step,add_mul,sum_add_distrib,h,ite_mul,zero_mul]
    rw [sum_ite_eq_of_mem _ _ _ m]

variable (L : Rows V)

def matrix (i : Fin L.length) (v : ↥(columns L)) := coefficient v.val (L.get i).terms
def rhs (i : Fin L.length) := -(L.get i).constant
def feasible (x : ↥(columns L) → ℚ) :=
  ∀ i, ∑ v : ↥(columns L), matrix L i v * x v ≤ rhs L i

theorem agrees (z : Memory V) :
    sat z L ↔ feasible L (fun v => read z v.val) := by
  have equ (i : Fin L.length) :
      Aff.eval z (L.get i) ≤ 0 ↔
        ∑ v : ↥(columns L), matrix L i v * read z v.val ≤ rhs L i := by
    have mem (a) (ha : a ∈ (L.get i).terms) : a.2 ∈ columns L :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,List.get_mem L i,
        List.mem_map.mpr ⟨a,ha,rfl⟩⟩)
    rw [Aff.eval,collect_linear z (columns L) _ mem,
      ← sum_attach,attach_eq_univ]
    unfold rhs matrix
    constructor <;> intro t <;> linarith only [t]
  constructor
  · intro h i
    exact (equ i).mp (h _ (List.get_mem _ i))
  · intro h x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact (equ i).mpr (h i)

def decode (x : ↥(columns L) → ℚ) : Memory V :=
  let v (k : Var V) := if h : k ∈ columns L then x ⟨k,h⟩ else 0
  fun i => ⟨v (.mass i),fun u w => v (.entry i u w)⟩

theorem exact_feasible : (∃ z, sat z L) ↔ ∃ x, feasible L x := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨_,(agrees L z).mp h⟩
  · rintro ⟨x,h⟩
    refine ⟨decode L x,(agrees ..).mpr ?_⟩
    have eq : (fun v : ↥(columns L) => read (decode L x) v.val) = x := by
      funext v
      obtain ⟨a,ha⟩ := v
      cases a <;> simp only [read,decode,dite_eq_left ha]
    rw [eq]
    exact h

end Polylog.Shared.LP
