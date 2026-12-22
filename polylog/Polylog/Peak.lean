import Polylog.BoxIndex

/-! Derive the bisection parameters from the entries. A height
certificate is used only to bound the trace. -/
namespace Polylog.Exact.Faces.Program
open Finset
variable {I K : Type} [Fintype I] [Fintype K] (P : Program I K)

def peak := max 1 (max (univ.sup fun i => (P.rhs i).natAbs)
  (max (univ.sup fun j => (P.price j).natAbs)
    (univ.sup fun i => univ.sup fun j => (P.A i j).natAbs)))

theorem peak_iff (M : ℕ) : P.peak ≤ M ↔ P.Small M := by
  have cmp (z : ℤ) : z.natAbs ≤ M ↔ |z| ≤ (M:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.symm
  simp only [peak,max_le_iff,Finset.sup_le_iff,mem_univ,true_implies,cmp]
  exact ⟨fun ⟨one,b,w,a⟩ => ⟨one,a,b,w⟩,fun h => ⟨h.one,h.rhs,h.price,h.entries⟩⟩

theorem peak_small : P.Small P.peak := (P.peak_iff _).mp le_rfl

end Polylog.Exact.Faces.Program

namespace Polylog.Shared.LP.Model
open Exact Exact.Faces
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)
    (run : UnitBox.Question → Bool)

def cap := (D.integral m).peak

def ask (q : D.Ask m) := run (D.asBox m q)
def logCalls := (D.integral m).report (D.flags m) (D.ask m run) (D.cap m)

theorem ask_correct (ok : ∀ q, run q = true ↔ UnitBox.Feasible q) (q : D.Ask m) :
    D.ask m run q = true ↔ q.Cube :=
  (ok _).trans ((D.asBox_iff m q).trans q.cube_iff_real.symm)

theorem logCalls_spec (ok : ∀ q, run q = true ↔ UnitBox.Feasible q) :
    Result (D.build m) D.price
      (((D.logCalls m run).1.map (D.integral m).recover).map (decode (D.dataRows m))) :=
  D.decode_result m ((D.integral m).optimize_box
    (D.integral m).peak_small (D.flags m) (D.ask m run) (D.integral_nn m)
    (D.covers m) (D.ask_correct m run ok))

theorem cap_bound {h : ℕ} (ht : D.DenseHeight m h) :
    D.cap m ≤ 2^Clear.digits (Fintype.card (D.Col m)) h :=
  ((D.integral m).peak_iff _).mpr (D.integral_size m ht)

theorem logCalls_bound {h : ℕ} (ht : D.DenseHeight m h) :
    let n := Fintype.card (D.Col m)
    let r := (D.dataRows m).length
    let e := Clear.digits n h
    (D.logCalls m run).2.length ≤ Gram.capBits (r+n) n e + (r+n) + 2 ∧
    ∀ c ∈ (D.logCalls m run).2,
      ((D.integral m).box (D.cap m) c.1 c.2).Height
        (2^Program.boxBits (r+n) n (r + (2*(r+n)+1) + n) e) := by
  have b := (D.integral m).query_count (D.integral m).peak_small (D.flags m)
    (D.ask m run) (D.cap_bound m ht)
  constructor
  · have le := b.1
    rw [D.flags_length,Fintype.card_sum,Fintype.card_fin] at le
    exact le
  · intro c hc
    have le := (D.integral m).question_bits (D.integral m).peak_small
      (D.cap_bound m ht) c.1 c.2 (b.2 c hc).1
    simp only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_unit,
      Id,Fintype.card_fin] at le
    exact le

end Polylog.Shared.LP.Model
