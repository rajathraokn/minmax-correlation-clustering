import Polylog.WeightRun
import Polylog.BisectRun

/-! Only the final ledger bound is needed. The existing correctness proof already controls both terminal counters. -/

namespace Polylog.Fund.Tally
open Finset Anchor Windows Shared
open Bare (Job collect)

section
variable {V : Type} [DecidableEq V] {P : Plan V} {d : Blueprint V} {metric : Matrix V}

theorem final_counters (ok : Blueprint.Checked P d P.J P.G.verts metric (1/2))
    (size : 2*P.G.verts.card ≤ 2^P.L) {v : V} (hv : v ∈ P.G.verts) :
    let endBook := (Bare.run P d P.G.verts Ledger.start).2
    endBook.entries v ≤ P.L ∧ endBook.payments v ≤ P.R*(P.L+1) := by
  let s := (d.task P P.G.verts initial).2
  have start : Good P initial (0 + reserve P.G.verts (2^P.J))
      (0 + reserve P.G.verts (2^P.J)) := by
    rw [zero_add]
    exact begin_run P
  have last : Good P s 0 0 := ((ok.compile _ (Subset.refl _)).sound initial 0 0 start).1
  have cap : credit P.R (s.book.entries v) (s.book.payments v) ≤ P.G.verts.card :=
    (single_le_sum (f := s.book.balance P.R) (fun _ _ => credit_nn P.pos _ _) hv).trans last.bank
  have pay := last.pivot hv
  have cnt := entries_le P.pos pay cap size
  have eq : (Bare.run P d P.G.verts Ledger.start).2 = s.book :=
    (congrArg Prod.snd (Bare.run_eq P d P.G.verts initial)).symm
  dsimp only
  rw [eq]
  exact ⟨cnt,pay.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ cnt))⟩

theorem pointwise (ok : Blueprint.Checked P d P.J P.G.verts metric (1/2))
    (size : 2*P.G.verts.card ≤ 2^P.L) (bound : Safe P P.J d)
    {v : V} (hv : v ∈ P.G.verts) :
    count P d P.G.verts Ledger.start v ≤ P.R*(P.L+1) := by
  have cnt := (final_counters ok size hv).1
  have h := bound P.G.verts Ledger.start v
  simp only [Ledger.start,Nat.mul_zero,Nat.add_zero,reserve,hv,ite_true] at h
  rw [Nat.mul_succ,add_comm]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left P.R cnt) P.R)
end

/-! Empty jobs can be skipped exactly, even when labels are observed away from the requested set. Every other job contributes at least one unit of vertex volume. -/

section
variable {V : Type} [DecidableEq V] (P : Plan V) (d : Blueprint V)

def volume := ∑ v ∈ P.G.verts, count P d P.G.verts Ledger.start v

variable {P d}

theorem total {metric : Matrix V} (ok : Blueprint.Checked P d P.J P.G.verts metric (1/2))
    (size : 2*P.G.verts.card ≤ 2^P.L) (bound : Safe P P.J d) :
    volume P d ≤ P.G.verts.card * (P.R * (P.L+1)) := by
  apply (sum_le_sum (s := P.G.verts) (fun _ hv => pointwise ok size bound hv)).trans_eq
  rw [sum_const,smul_eq_mul]

theorem empty (P : Plan V) (d : Blueprint V) (s : Ledger V) :
    Bare.run P d ∅ s = (fun _ => 0,s) := by
  cases d with
  | leaf => rfl
  | branch D old fresh =>
    have l : (Blueprint.blank D).oldList ∅ = [] := by
      simp [Machine.oldList,Machine.domain]
    dsimp only [Bare.run,Bare.node]
    rw [l]
    rfl
end

/-! Apply the extraction estimate to the exact successful walk at a terminal state. The resulting cubic bound on total vertex volume is independent of the accuracy exponent. -/

section
open Work
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {s : Compute.State V} {x : RootPoint V} {d : Blueprint V}
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick

theorem successful (pos : 0 < G.verts.card) (hb : 0 < b) (inv : (referenceStore G b k).inv s)
    (query : (referenceStore G b k).query G k s = some x)
    (trace : (referenceStore G b k).trace G b k s x = .ok d) :
    let P := Machine.plan G b k
    volume P d ≤ G.verts.card * (P.R * (P.L+1)) ∧
    ∀ v ∈ G.verts, let book := (Bare.run P d G.verts Ledger.start).2
                  book.entries v ≤ P.L ∧ book.payments v ≤ P.R*(P.L+1) := by
  let P := Machine.plan G b k
  let r := Store.root G b k x
  let read := (referenceStore G b k).read s x
  have h := reference_local G b k pos hb
  have valid : Reader.Valid P read r :=
    ⟨(Frame.first_size (A := chooseScale G.verts.card b) pos rfl).1,h.page s inv x query⟩
  have z : Reader.walk P read r.k [] r = .ok d := trace
  have safe : Safe P P.J d := walk valid r.k .start d z
  have ok := valid.complete
  rw [z] at ok
  have checked : Blueprint.Checked P d P.J P.G.verts r.d (1/2) := ok
  have size : 2*P.G.verts.card ≤ 2^P.L := Nat.le_pow_clog (by decide : 1 < 2) _
  exact ⟨total checked size safe,fun _ hv => final_counters checked size hv⟩

theorem graph_bound (pos : 0 < G.verts.card) (hb : 0 < b) (inv : (referenceStore G b k).inv s)
    (query : (referenceStore G b k).query G k s = some x)
    (trace : (referenceStore G b k).trace G b k s x = .ok d) :
    volume (Machine.plan G b k) d ≤ G.verts.card * (8*G.verts.card * (2*G.verts.card+1)) := by
  let A := chooseScale G.verts.card b
  have l : A.L ≤ 2*G.verts.card := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have r : A.R ≤ 8*G.verts.card :=
    (choose_valid pos hb).reserve.trans (by change 4*A.L ≤ 8*G.verts.card; omega)
  exact (successful pos hb inv query trace).1.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul r (Nat.succ_le_succ l)))
end

end Polylog.Fund.Tally
