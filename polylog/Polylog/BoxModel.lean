import Polylog.ClearProgram
import Polylog.ModelDecision

/-! The finite LP used in both clustering optimizations. -/
namespace Polylog.Shared.LP.Model
open Exact Exact.Faces
variable {V I : Type} [DecidableEq I] (D : Model V I) (m : ℕ)

theorem constant_zero : D.price.constant = 0 := by
  unfold price
  induction D.order.dedup with
  | nil => rfl
  | cons i l ih => simp only [addTerms,Aff.add,q,Aff.mass,zero_add]; exact ih

variable [DecidableEq V]
abbrev dataRows := retainPrice (D.build m) D.price
abbrev Col := ↥(columns (D.dataRows m))
abbrev Id := Fin (D.dataRows m).length
abbrev Ask := Question (Index (D.Id m) (D.Col m)) (D.Col m)
def weights (v : D.Col m) := coefficient v.val D.price.terms
def integral : Program (D.Id m) (D.Col m) :=
  Clear.program (matrix (D.dataRows m)) (rhs (D.dataRows m)) (D.weights m)

def flags : List (D.Id m ⊕ D.Col m) :=
  (List.finRange _).map Sum.inl ++ (orderKeys (D.dataRows m)).map Sum.inr

theorem covers (i) : i ∈ D.flags m := by
  cases i with
  | inl r => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange r))
  | inr j => exact List.mem_append_right _ (List.mem_map_of_mem (order_all _ j))

theorem flags_length : (D.flags m).length = (D.dataRows m).length + Fintype.card (D.Col m) := by
  simp only [flags,List.length_append,List.length_map,List.length_finRange,orderKeys,List.length_attach]
  rw [Fintype.card_coe (columns (D.dataRows m))]
  simp only [keys,columns,List.card_toFinset]

theorem integral_rows (x) :
    (∀ i, (D.integral m).row i x ≤ 0) ↔ feasible (D.dataRows m) x := Clear.rows ..

theorem integral_price (x) :
    (D.integral m).cost x = amount (D.build m) D.price x * Clear.scale (D.weights m) 0 :=
  Clear.objective ..

theorem integral_size {h : ℕ} (ht : D.DenseHeight m h) :
    (D.integral m).Small (2^Clear.digits (Fintype.card (D.Col m)) h) :=
  Clear.small (fun i => (ht.1 i).2) (fun i => (ht.1 i).1) (fun v => ht.2.2 v.val)

theorem integral_nn (x) (hx : ∀ i, (D.integral m).row i x ≤ 0) : 0 ≤ (D.integral m).cost x := by
  let L := D.dataRows m
  have read_eq : (fun v : ↥(columns L) => read (decode L x) v.val) = x := by
    funext v
    obtain ⟨a,ha⟩ := v
    cases a <;> simp only [read,decode,dite_eq_left ha]
  have ok : sat (decode L x) L :=
    (agrees ..).mpr (by rw [read_eq]; exact (D.integral_rows m x).mp hx)
  have h := D.nonnegative m _ ((sat_append ..).mp ok).1
  rw [amount_eq (D.build m) D.price,D.constant_zero,zero_add,read_eq] at h
  rw [D.integral_price]
  exact mul_nonneg h (Clear.positive ..).le

theorem decode_result {r} (ok : Correct (D.integral m).row (D.integral m).cost r) :
    Result (D.build m) D.price (r.map (decode (D.dataRows m))) := by
  cases r with
  | none =>
    intro z hz
    have mem : sat z (D.dataRows m) := (sat_append ..).mpr ⟨hz,(sat_le ..).mpr le_rfl⟩
    exact ok _ ⟨(D.integral_rows m _).mpr ((agrees _ z).mp mem),by simp⟩
  | some x =>
    obtain ⟨good,best⟩ := ok
    apply minimum_of_matrix
    refine ⟨(D.integral_rows m _).mp good.1,?_⟩
    intro y hy
    have bound := best y ⟨(D.integral_rows m _).mpr hy, by simp⟩
    rw [D.integral_price m x,D.integral_price m y] at bound
    exact (mul_le_mul_iff_left₀ (Clear.positive ..)).mp bound

variable (h : ℕ) (oracle : D.Ask m → Bool)
def calls := (D.integral m).report (D.flags m) oracle (2^Clear.digits (Fintype.card (D.Col m)) h)

noncomputable def byBox :=
  (((D.calls m h oracle).1.map (D.integral m).recover).map (decode (D.dataRows m))).map D.output

theorem byBox_spec {K : Set (I → ℚ)} (p : Projects D.active K D.rows D.value)
    (ht : D.DenseHeight m h) (ok : ∀ q, oracle q = true ↔ q.Cube) :
    Decision D.active m K (D.byBox m h oracle) :=
  D.correct m p (D.decode_result m ((D.integral m).optimize_box
    (D.integral_size m ht) (D.flags m) oracle (D.integral_nn m) (D.covers m) ok))

theorem calls_bound (ht : D.DenseHeight m h) :
    let n := Fintype.card (D.Col m)
    let r := (D.dataRows m).length
    let e := Clear.digits n h
    (D.calls m h oracle).2.length ≤ Gram.capBits (r+n) n e + (r+n) + 2 ∧
    ∀ c ∈ (D.calls m h oracle).2,
      ((D.integral m).box (2^e) c.1 c.2).Height
        (2^Program.boxBits (r+n) n (r + (2*(r+n)+1) + n) e) := by
  let e := Clear.digits (Fintype.card (D.Col m)) h
  have b := (D.integral m).query_count (D.integral_size m ht) (D.flags m) oracle
    (show 2^e ≤ 2^e from le_rfl)
  constructor
  · have le := b.1
    rw [D.flags_length, Fintype.card_sum, Fintype.card_fin] at le
    exact le
  · intro c hc
    have le := (D.integral m).question_bits (D.integral_size m ht)
      (show 2^e ≤ 2^e from le_rfl) c.1 c.2 (b.2 c hc).1
    simp only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_unit,
      Id,Fintype.card_fin] at le
    exact le

end Polylog.Shared.LP.Model
