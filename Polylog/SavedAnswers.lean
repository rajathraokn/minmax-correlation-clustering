import Polylog.SavedTape

/-! Materialize every coordinate of both projections of an answer.
Infeasibility occupies one empty slot. The last slot is used for
every later time, so reads cannot invoke the solver again. -/
namespace Polylog.Fund.Packed
open Shared.LP Finset
variable {I V : Type} [DecidableEq I]

structure Vector {I : Type} (order : List I) where
  data : Array ℚ
  size : data.size = order.length

def vector (order : List I) (f : I → ℚ) : Vector order :=
  ⟨(order.map f).toArray,by simp⟩

namespace Vector
variable {order : List I}

def read (z : Vector order) (covers : ∀ i, i ∈ order) (i : I) :=
  z.data[order.idxOf i]'(by rw [z.size]; exact List.idxOf_lt_length_iff.mpr (covers i))

theorem read_vector (all : ∀ i, i ∈ order) (f : I → ℚ) : (vector order f).read all = f := by
  funext i
  simp only [read,vector,List.getElem_toArray,List.getElem_map,List.getElem_idxOf]

end Vector

abbrev Saved (order : List I) := Option (Vector order × Vector order)

def store (order : List I) (a : Answer I) : Saved order :=
  a.map (fun p => (vector order p.1,vector order p.2))

def unpack {order : List I} (all : ∀ i, i ∈ order) (a : Saved order) : Answer I :=
  a.map (fun p => (p.1.read all,p.2.read all))

theorem unpack_store {order : List I} (all : ∀ i, i ∈ order) (a : Answer I) :
    unpack all (store order a) = a := by
  cases a <;> simp [unpack,store,Vector.read_vector]

structure Batch (order : List I) (n : ℕ) where
  rows : Array (Saved order)
  size : rows.size = n+1

def collect (order : List I) (n : ℕ) (f : ℕ → Answer I) : Batch order n :=
  ⟨Array.ofFn (fun i : Fin (n+1) => store order (f i)),by simp⟩

variable {order : List I} {n : ℕ}

def Batch.get (B : Batch order n) (all : ∀ i, i ∈ order) (i : ℕ) :=
  unpack all (B.rows[min i n]'(by rw [B.size]; exact Nat.lt_succ_of_le (min_le_right ..)))

theorem get_collect {f : ℕ → Answer I} (h : StopsAt n f) (all : ∀ i, i ∈ order) :
    (collect order n f).get all = f := by
  funext i
  simp only [Batch.get,collect,Array.getElem_ofFn,unpack_store,h.clamp]

def cells (s : Saved order) := match s with
  | none => 0
  | some (p,q) => p.data.size + q.data.size

omit [DecidableEq I] in
theorem cells_list (xs : List (Saved order)) :
    (xs.map cells).sum ≤ xs.length * (2*order.length) := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    apply Nat.add_le_add ih
    rcases s with _ | ⟨p,q⟩
    · exact Nat.zero_le _
    · change p.data.size + q.data.size ≤ _
      rw [p.size,q.size,two_mul]

omit [DecidableEq I] in
theorem Batch.cells_le (B : Batch order n) :
    (B.rows.toList.map cells).sum ≤ (n+1)*(2*order.length) := by
  have b := cells_list B.rows.toList
  rw [Array.length_toList,B.size] at b
  exact b

abbrev Axis (V : Type) := V × (V × V) × V

variable [LinearOrder V] [Fintype V]
def axes (V : Type) [LinearOrder V] [Fintype V] : List (Axis V) :=
  let vs := (univ : Finset V).sort
  vs ×ˢ (pairs V ×ˢ vs)

theorem axes_length (V : Type) [LinearOrder V] [Fintype V] :
    (axes V).length = (Fintype.card V)^4 := by
  simp only [axes,List.length_product,length_sort,card_univ,length]
  ring

theorem axes_all (i : Axis V) : i ∈ axes V := by
  rcases i with ⟨_,⟨_,_⟩,_⟩
  simp [axes,pairs,List.mem_product]

end Polylog.Fund.Packed
