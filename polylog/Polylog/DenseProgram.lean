import Polylog.BuildPeak

/-! No dimensions or height parameters are supplied with a dense program.
The row list length gives the number of constraints and the price vector
length gives the number of columns even if there are no constraints. -/
namespace Polylog.Exact
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Faces

def dense {I K : Type} {m n : ℕ} (d : Fin m ≃ I) (e : Fin n ≃ K)
    (A : I → K → ℚ) (b : I → ℚ) (w : K → ℚ) :=
  pairBits (series d (fun i => linear e (A i) (b i)),vector e w)

def integerTable {I K : Type} {m n : ℕ} (d : Fin m ≃ I) (e : Fin n ≃ K) (P : Program I K) :=
  pairBits (series d (fun i => intLine e (P.A i) (P.rhs i)),vector e (fun j => P.price j))

theorem peak_rows {I K : Type} [Fintype I] [Fintype K] (P : Program I K) :
    P.peak = max 1 (max (Finset.univ.sup fun j => (P.price j).natAbs)
      (Finset.univ.sup fun i => max (P.rhs i).natAbs (Finset.univ.sup fun j => (P.A i j).natAbs))) := by
  apply eq_of_forall_ge_iff
  intro t
  simp only [Program.peak,max_le_iff,Finset.sup_le_iff,Finset.mem_univ,true_implies,forall_and]
  tauto

namespace Builds
variable {X : Type*} {s : X → Word} {I K : X → Type} {m n : X → ℕ}
    {d : ∀ x, Fin (m x) ≃ I x} {e : ∀ x, Fin (n x) ≃ K x}
    {A : ∀ x, I x → K x → ℚ} {b : ∀ x, I x → ℚ} {w : ∀ x, K x → ℚ}
    {P : ∀ x, Program (I x) (K x)}

theorem rows (h : Builds s (fun x => integerTable (d x) (e x) (P x))) :
    Builds s (fun x => series (d x) fun i => intLine (e x) ((P x).A i) ((P x).rhs i)) :=
  h.next extractPrefix_computes (fun _ => extractPrefix_pairBits ..)

theorem prices (h : Builds s (fun x => integerTable (d x) (e x) (P x))) :
    Builds s (fun x => vector (e x) fun j => ((P x).price j:ℚ)) :=
  h.next discardPrefix_computes (fun _ => discardPrefix_pairBits ..)

variable [∀ x, Fintype (K x)]

theorem integral (h : Builds s (fun x => dense (d x) (e x) (A x) (b x) (w x))) :
    Builds s (fun x => integerTable (d x) (e x) (Clear.program (A x) (b x) (w x))) := by
  have r : Builds s (fun x => series (d x) fun i => linear (e x) (A x i) (b x i)) :=
    h.next extractPrefix_computes (fun _ => extractPrefix_pairBits ..)
  have p : Builds s (fun x => linear (e x) (w x) 0) :=
    (h.next discardPrefix_computes (b := fun x => vector (e x) (w x))
      (fun _ => discardPrefix_pairBits ..)).pair (const _ (BinaryRational.encode 0))
  let C := fun x => Clear.program (A x) (b x) (w x)
  have rr : Builds s (fun x => series (d x) fun i => intLine (e x) ((C x).A i) ((C x).rhs i)) := by
    refine r.visit (const s []) ?_
    have l := right (fun _ : Sigma I => []) (fun q => linear (e q.1) (A q.1 q.2) (b q.1 q.2))
    exact l.clear
  exact rr.pair p.clear.intCoeff

variable [∀ x, Fintype (I x)]

theorem peak (h : Builds s (fun x => integerTable (d x) (e x) (P x))) :
    Builds s (fun x => (P x).peak.bits) := by
  let f := fun x i => max ((P x).rhs i).natAbs (Finset.univ.sup fun j => ((P x).A i j).natAbs)
  have r : Builds s (fun x => series (d x) fun i => (f x i).bits) := by
    refine h.rows.visit (const s []) ?_
    have l := right (fun _ : Sigma I => []) (fun q =>
      intLine (e q.1) ((P q.1).A q.2) ((P q.1).rhs q.2))
    exact l.rowMax
  have one : Builds s (fun _ => Nat.bits 1) := const _ _
  exact (one.maxPair (h.prices.magnitudes.maximum.maxPair r.maximum)).change
    (fun x => congrArg Nat.bits (peak_rows (P x)).symm)

theorem dimensions (h : Builds s (fun x => integerTable (d x) (e x) (P x))) :
    Builds s (fun x => Scales.input (m x) (n x) (P x).peak) :=
  h.rows.count.pack h.prices.positions.count h.peak

end Builds
end Polylog.Exact
