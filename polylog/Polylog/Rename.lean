import Polylog.Encode
import Mathlib.Data.Nat.Pairing

/-! Address a block by a pair of integers. Different components of
one LP have disjoint local memories. Combining assignments is a proof
operation, so it need not be performed by an optimizer. -/
namespace Polylog.Shared.LP
variable {V I : Type}

def Var.move (f : ℕ → ℕ) : Var V → Var V
  | .mass i => .mass (f i)
  | .entry i u v => .entry (f i) u v

def Aff.move (f : ℕ → ℕ) (x : Aff V) :=
  Aff.mk x.constant (x.terms.map fun a => (a.1,a.2.move f))

theorem eval_move (z : Memory V) (f : ℕ → ℕ) (x : Aff V) :
    Aff.eval z (x.move f) = Aff.eval (z ∘ f) x := by
  have act (a : Var V) : read z (a.move f) = read (z ∘ f) a := by cases a <;> rfl
  simp only [Aff.move,Aff.eval,List.map_map,Function.comp_def,act]

def move (f : ℕ → ℕ) (l : Rows V) := l.map (Aff.move f)

@[simp] theorem sat_move (z : Memory V) (f : ℕ → ℕ) (l : Rows V) :
    sat z (move f l) ↔ sat (z ∘ f) l := by
  simp only [sat,move,List.forall_mem_map,eval_move]

def bundle (order : List I) (l : I → Rows V) := order.flatMap l

theorem sat_bundle (z : Memory V) {order : List I} (all : ∀ i, i ∈ order) (l : I → Rows V) :
    sat z (bundle order l) ↔ ∀ i, sat z (l i) := by
  constructor
  · intro h i a ha
    exact h a (List.mem_flatMap.mpr ⟨i,all i,ha⟩)
  · intro h a ha
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp ha
    exact h i a mem

def slot (i k : ℕ) := Nat.pair i k + 2

theorem assemble {code : I → ℕ} (inj : Function.Injective code)
    (x y : Block V) (w : I → Memory V) :
    ∃ z : Memory V, z 0 = x ∧ z 1 = y ∧ ∀ i, z ∘ slot (code i) = w i := by
  classical
  let t (j : ℕ) := if h : ∃ i, code i = j then w (Classical.choose h) else fun _ => x
  have eq (i : I) : t (code i) = w i := by
    have mem : ∃ a, code a = code i := ⟨i,rfl⟩
    rw [show t (code i) = w (Classical.choose mem) from dite_eq_left mem]
    rw [inj (Classical.choose_spec mem)]
  let z : Memory V
    | 0 => x
    | 1 => y
    | n+2 => t (Nat.unpair n).1 (Nat.unpair n).2
  refine ⟨z,rfl,rfl,fun i => ?_⟩
  funext k
  simp only [Function.comp_apply,slot,z,Nat.unpair_pair,eq]

theorem rank_inj [BEq I] [LawfulBEq I] {order : List I} (all : ∀ i, i ∈ order) :
    Function.Injective (fun i => order.idxOf i) := by
  intro i j h
  have hi : order[order.idxOf i]? = some i := List.getElem?_idxOf (all i)
  have hj : order[order.idxOf j]? = some j := List.getElem?_idxOf (all j)
  change order.idxOf i = order.idxOf j at h
  rw [h,hj] at hi
  exact Option.some.inj hi.symm

end Polylog.Shared.LP

