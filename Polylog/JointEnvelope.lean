import Polylog.JointMaximum

/-! Equality follows by comparing upper bounds, so repeated queries and empty families require no special cases. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open Shared (envelope envelope_nn envelope_ge envelope_le)
open Fund.Packed (axes vector arrayWord Axis)

theorem max_le (xs : List ℚ) (a z : ℚ) :
    xs.foldl max a ≤ z ↔ a ≤ z ∧ ∀ t ∈ xs, t ≤ z := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons,ih,max_le_iff,List.forall_mem_cons,and_assoc]

variable {V J : Type} (A : Form V J) (order : List ↥A.I) (all : ∀ i, i ∈ order)
include all

theorem envelope_eq (x : Form.Vector V J) (u v : V) :
    (order.map (fun i => 128*A.E*x (u,i.val,v))).foldl max 0 = A.shared x u v := by
  apply le_antisymm
  · rw [max_le,List.forall_mem_map]
    exact ⟨envelope_nn A.I (128*A.E) (Form.atPair x) u v,fun i _ => envelope_ge A.I (128*A.E) (Form.atPair x) i.property u v⟩
  · have h := (max_le (order.map fun i => 128*A.E*x (u,i.val,v)) 0 _).mp le_rfl
    apply envelope_le A.I (128*A.E) (Form.atPair x) h.1
    intro i hi
    exact h.2 _ (List.mem_map.mpr ⟨⟨i,hi⟩,all _,rfl⟩)

variable [LinearOrder V] [Fintype V] (c : V → Word)

omit all in
theorem axis_eq (hc : Function.Injective c) (x : Axis V → ℚ) (p : Axis V) :
    readPair (axesWord (setKey c Finset.univ)) (arrayWord (Fund.Packed.vector (axes V) x).data)
      (duo c (duo (duo c c) c) p) = BinaryRational.encode (x p) := by
  have inj := duo_injection hc (duo_injection (duo_injection hc hc) hc)
  rw [readPair,axesWord_eq,index_eq _ inj (Fund.Packed.axes_all p)]
  have h := Fund.Packed.vector_lookup Fund.Packed.axes_all (Fund.Packed.vector (axes V) x) p
  rw [Fund.Packed.Vector.read_vector] at h
  exact h

end Polylog.Exact.JointBits
