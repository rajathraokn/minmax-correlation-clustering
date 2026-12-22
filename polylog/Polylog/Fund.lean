import Polylog.Ledger
import Polylog.Guarantee
import Polylog.Distances

/-! No execution tree in the approximation certificate. One monotone
matrix records all payments for positive edges. The two reserves are
proof parameters only and do not enter the selector. -/
namespace Polylog.Fund
open Finset Shared
variable {V : Type}

structure Plan (V : Type) where
  G : Graph V
  B : ℚ
  L : ℕ
  J : ℕ
  bn : 0 ≤ B

namespace Plan
variable (P : Plan V)
def R := 2^P.J
def rate := 128*(2^24)^P.J*(4800*P.L*P.R)^2
def factor := 2 + P.rate*(P.R*(P.L+1)*(1+(P.J+1)))
def unitCost := ((1+(P.J+1) : ℕ) : ℚ)*P.B
def weight (x : Matrix V) (u : V) := ∑ v ∈ P.G.verts, P.G.pos u v * x u v

theorem unit_nn : 0 ≤ P.unitCost := mul_nonneg (Nat.cast_nonneg _) P.bn
theorem pos : 0 < P.R := by unfold R; positivity

theorem compare : P.factor ≤ Graph.factor (Graph.price P.L P.J) (4^P.J) P.L P.J := by
  have sq : P.J+1 ≤ (P.J+1)^2 := by nlinarith
  have r : P.R ≤ 4^P.J := Nat.pow_le_pow_left (by decide : 2 ≤ 4) _
  have pr : P.rate ≤ Graph.price P.L P.J := by
    unfold rate Graph.price
    gcongr
  unfold factor Graph.factor
  gcongr

theorem plus (x y : Matrix V) (u : V) :
    P.weight (fun v w => x v w + y v w) u = P.weight x u + P.weight y u := by
  simp only [weight,mul_add,sum_add_distrib]

end Plan

structure State (V : Type) where
  book : Ledger V
  score : Matrix V

def initial : State V := ⟨Ledger.start,fun _ _ => 0⟩
def reserve [DecidableEq V] (U : Finset V) (k : ℕ) (u : V) := if u ∈ U then k else 0

def Covers (P : Plan V) (s : State V) (u v : V) := 1 ≤ P.rate * s.score u v
def Paid (P : Plan V) (s : State V) (u v : V) := Covers P s u v ∧ Covers P s v u

structure Good (P : Plan V) (s : State V) (pay cost : V → ℕ) : Prop where
  bank : s.book.Within P.G.verts P.R
  nn : ∀ u v, 0 ≤ s.score u v
  pays : ∀ u ∈ P.G.verts, s.book.payments u + pay u ≤ P.R * (s.book.entries u+1)
  bills : ∀ u ∈ P.G.verts, P.weight s.score u + cost u * P.unitCost ≤
      (↑(P.R * (s.book.entries u+1) : ℕ) : ℚ) * P.unitCost

variable {P : Plan V} {s t : State V} {a b c d : V → ℕ} {u v : V}

theorem Paid.swap (h : Paid P s u v) : Paid P s v u := h.symm

theorem Paid.grow (h : Paid P s u v) (le : s.score ≤ t.score) : Paid P t u v :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_left (le u v) (Nat.cast_nonneg _)),
   h.2.trans (mul_le_mul_of_nonneg_left (le v u) (Nat.cast_nonneg _))⟩

theorem Good.weaken (h : Good P s a b) (ac : c ≤ a) (bd : d ≤ b) : Good P s c d :=
  ⟨h.bank,h.nn,fun x hx => (Nat.add_le_add_left (ac x) _).trans (h.pays x hx),
   fun x hx => (add_le_add_right (mul_le_mul_of_nonneg_right
     (Nat.cast_le.mpr (bd x)) P.unit_nn) _).trans (h.bills x hx)⟩

theorem Good.pivot (h : Good P s a b) (hu : u ∈ P.G.verts) :
    s.book.payments u ≤ P.R*(s.book.entries u+1) :=
  (Nat.le_add_right _ _).trans (h.pays u hu)

theorem Good.total (h : Good P s a b) (size : 2*P.G.verts.card ≤ 2^P.L)
    (hu : u ∈ P.G.verts) :
    P.weight s.score u ≤ (↑(P.R * (P.L+1) : ℕ) : ℚ)*P.unitCost := by
  have cap : credit P.R (s.book.entries u) (s.book.payments u) ≤ P.G.verts.card :=
    (single_le_sum (f := s.book.balance P.R) (fun _ _ => credit_nn P.pos _ _) hu).trans h.bank
  have cnt := entries_le P.pos (h.pivot hu) cap size
  exact ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) P.unit_nn)).trans
    (h.bills u hu)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.succ_le_succ cnt))) P.unit_nn)

theorem begin_run [DecidableEq V] (P : Plan V) :
    Good P initial (reserve P.G.verts P.R) (reserve P.G.verts P.R) := by
  refine ⟨Ledger.initial ..,fun _ _ => le_rfl,fun x hx => ?_,fun x hx => ?_⟩
  · simp [reserve,initial,Ledger.start,hx]
  · simp [reserve,initial,Ledger.start,hx,Plan.weight]

end Polylog.Fund

