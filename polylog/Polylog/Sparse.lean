import Polylog.Flatten
import Mathlib.Data.Finset.Sort

/-! Concrete sparse rational affine rows. The order on vertices is
used only to enumerate finite sets. No coefficient mentions a previous
optimizer. -/
namespace Polylog.Shared.LP
open Finset
variable {V : Type}

inductive Var (V : Type)
  | mass (i : ℕ)
  | entry (i : ℕ) (u v : V)
  deriving DecidableEq

def read (z : Memory V) : Var V → ℚ
  | .mass i => (z i).m
  | .entry i u v => (z i).x u v

structure Aff (V : Type) where
  constant : ℚ
  terms : List (ℚ × Var V)

namespace Aff
def eval (z : Memory V) (x : Aff V) :=
  x.constant + (x.terms.map fun a => a.1*read z a.2).sum

def lit (q : ℚ) : Aff V := ⟨q,[]⟩
def mass (i : ℕ) : Aff V := ⟨0,[(1,.mass i)]⟩
def entry (i : ℕ) (u v : V) : Aff V := ⟨0,[(1,.entry i u v)]⟩
def add (x y : Aff V) : Aff V := ⟨x.constant+y.constant,x.terms ++ y.terms⟩
def times (q : ℚ) (x : Aff V) : Aff V :=
  ⟨q*x.constant,x.terms.map fun a => (q*a.1,a.2)⟩
def sub (x y : Aff V) := add x (times (-1) y)

variable (z : Memory V)
@[simp] theorem eval_lit (q : ℚ) : eval z (lit q) = q := by simp [lit,eval]
@[simp] theorem eval_mass (i : ℕ) : eval z (mass i) = (z i).m := by simp [mass,eval,read]
@[simp] theorem eval_entry (i : ℕ) (u v : V) :
    eval z (entry i u v) = (z i).x u v := by simp [eval,entry,read]
@[simp] theorem eval_add (x y : Aff V) : eval z (add x y) = eval z x + eval z y := by
  simp only [add,eval,List.map_append,List.sum_append]
  ring

@[simp] theorem eval_times (q : ℚ) (x : Aff V) : eval z (times q x) = q*eval z x := by
  simp only [eval,times,List.map_map,Function.comp_def,mul_add,mul_assoc]
  congr 1
  generalize x.terms = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

@[simp] theorem eval_sub (x y : Aff V) : eval z (sub x y) = eval z x - eval z y := by
  simp [sub,sub_eq_add_neg]

def collect (g : V → Aff V) : List V → Aff V
  | [] => lit 0
  | a :: l => add (g a) (collect g l)

theorem eval_collect (g : V → Aff V) (l : List V) :
    eval z (collect g l) = (l.map fun a => eval z (g a)).sum := by
  induction l with
  | nil => simp [collect]
  | cons a l ih => simp [collect,ih]

variable [LinearOrder V]
def total (S : Finset V) (g : V → Aff V) := collect g S.sort

@[simp] theorem eval_total (S : Finset V) (g : V → Aff V) :
    eval z (total S g) = ∑ a ∈ S, eval z (g a) := by
  rw [total,eval_collect,← List.sum_toFinset _ (S.sort_nodup (· ≤ ·)),sort_toFinset]

def average (i : ℕ) (A D : Finset V) :=
  times (((A.card:ℚ)*D.card)⁻¹) (total A fun u => total D fun v => entry i u v)

@[simp] theorem eval_average (i : ℕ) (A D : Finset V) :
    eval z (average i A D) = mean A D (z i).x := by
  simp [average,mean,div_eq_inv_mul]

end Aff

abbrev Rows (V : Type) := List (Aff V)
def sat (z : Memory V) (l : Rows V) := ∀ a ∈ l, Aff.eval z a ≤ 0
def leRow (x y : Aff V) : Rows V := [x.sub y]
def eqRow (x y : Aff V) : Rows V := leRow x y ++ leRow y x

variable (z : Memory V)
@[simp] theorem sat_le (x y : Aff V) :
    sat z (leRow x y) ↔ Aff.eval z x ≤ Aff.eval z y := by
  simp [sat,leRow]
@[simp] theorem sat_append (l r : Rows V) : sat z (l ++ r) ↔ sat z l ∧ sat z r := by
  simp only [sat,List.forall_mem_append]
@[simp] theorem sat_eq (x y : Aff V) :
    sat z (eqRow x y) ↔ Aff.eval z x = Aff.eval z y := by
  rw [eqRow,sat_append,sat_le,sat_le,le_antisymm_iff]

variable [LinearOrder V]
def each (S : Finset V) (g : V → Rows V) := S.sort.flatMap g

@[simp] theorem sat_each (S : Finset V) (g : V → Rows V) :
    sat z (each S g) ↔ ∀ u ∈ S, sat z (g u) := by
  constructor
  · intro h a ha x hx
    exact h x (List.mem_flatMap.mpr ⟨a,(mem_sort ..).mpr ha,hx⟩)
  · intro h x mem
    obtain ⟨a,ma,mx⟩ := List.mem_flatMap.mp mem
    exact h a ((mem_sort ..).mp ma) x mx

end Polylog.Shared.LP
