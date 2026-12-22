import Polylog.CallTrace

namespace Polylog.Exact.Faces.Program
open Finset
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (P : Program I K) (M : ℕ)

def cutoff (I K : Type) [Fintype I] [Fintype K] (M : ℕ) :=
  amountLimit I K M * denLimit I K M ^ 2

def magnitude (I K : Type) [Fintype I] [Fintype K] (M j : ℕ) :=
  M + denLimit I K M ^ 2 * M + j

def boxScale (I K : Type) [Fintype I] [Fintype K] (M j : ℕ) :=
  denLimit (Index I K) K (magnitude I K M j) + 1

def box (s : Finset (I ⊕ K)) (j : ℕ) :=
  (P.question (denLimit I K M) s j).rescale (boxScale I K M j)

variable {M} (size : P.Small M)
include size

theorem box_correct (s : Finset (I ⊕ K)) (j : ℕ) :
    (P.box M s j).Cube ↔ ∃ x, Meets P.row s x ∧ P.cost x*(denLimit I K M:ℚ)^2 ≤ j := by
  let D := denLimit I K M
  have one : 1 ≤ magnitude I K M j := by
    have := size.one
    unfold magnitude
    omega
  exact ((P.question D s j).cube_iff (P.question_height size D s j) one).trans
    (P.question_iff D s j)

theorem box_height (s : Finset (I ⊕ K)) (j : ℕ) :
    (P.box M s j).Height (boxScale I K M j * magnitude I K M j) :=
  Question.rescale_height _ (P.question_height size _ _ _) (Nat.succ_pos _)

variable (order : List (I ⊕ K)) (oracle : Question (Index I K) K → Bool)

def report (M : ℕ) :=
  selectLog order (fun s j => oracle (P.box M s j)) (cutoff I K M)

theorem query_count {e : ℕ} (ht : M ≤ 2^e) :
    let calls := (P.report order oracle M).2
    calls.length ≤ Gram.capBits (Fintype.card (I ⊕ K)) (Fintype.card K) e + order.length+2 ∧
      ∀ c ∈ calls, c.2 ≤ cutoff I K M ∧
        (P.box M c.1 c.2).Height (boxScale I K M c.2 * magnitude I K M c.2) := by
  obtain ⟨_,len,mem⟩ := selectLog_spec order (fun s j => oracle (P.box M s j)) (cutoff I K M)
  have lim : Nat.clog 2 (cutoff I K M+1) ≤
      Gram.capBits (Fintype.card (I ⊕ K)) (Fintype.card K) e+1 := Gram.levels _ _ _ ht
  exact ⟨len.trans (by omega),fun c hc => ⟨mem c hc,P.box_height size _ _⟩⟩

theorem optimize_box (nn : ∀ x, (∀ i, P.row i x ≤ 0) → 0 ≤ P.cost x)
    (all : ∀ i, i ∈ order) (ok : ∀ q, oracle q = true ↔ q.Cube) :
    Correct P.row P.cost ((P.report order oracle M).1.map P.recover) := by
  let ask := fun s j => oracle (P.box M s j)
  have spec : Tests P.row P.cost (denLimit I K M) ask :=
    fun s j => (ok _).trans (P.box_correct size s j)
  have eq := (selectLog_spec order ask (cutoff I K M)).1
  unfold report
  rw [eq]
  exact P.optimize size nn all spec

end Polylog.Exact.Faces.Program

namespace Polylog.Exact.Faces.Program
variable {I K : Type} [Fintype I] [Fintype K]

def queryBits (m n e : ℕ) := e + 2 * Gram.detBits m n e + Gram.capBits m n e + 2

def boxBits (m n r e : ℕ) :=
  let q := queryBits m n e
  Gram.detBits r n q + 1 + q

theorem magnitude_le (I K : Type) [Fintype I] [Fintype K] {M e j : ℕ}
    (ht : M ≤ 2^e) (le : j ≤ cutoff I K M) :
    magnitude I K M j ≤ 2^queryBits (Fintype.card (I ⊕ K)) (Fintype.card K) e := by
  let m := Fintype.card (I ⊕ K)
  let n := Fintype.card K
  let d := Gram.detBits m n e
  let c := Gram.capBits m n e
  let q := e+2*d+c
  have det : denLimit I K M ≤ 2^d := Gram.limit_le m n e ht
  have cap : j ≤ 2^c := le.trans (Gram.cap_le m n e ht)
  have a : M ≤ 2^q := ht.trans (Nat.pow_le_pow_right (by decide) (by unfold q; omega))
  have b : denLimit I K M ^ 2 * M ≤ 2^q := by
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left det 2) ht).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold q; omega)
  have t : j ≤ 2^q := cap.trans (Nat.pow_le_pow_right (by decide) (by unfold q; omega))
  change M+denLimit I K M^2*M+j ≤ 2^(q+2)
  rw [pow_add]
  omega

variable [DecidableEq I] [DecidableEq K] (P : Program I K) {M : ℕ}

theorem question_bits {e : ℕ} (size : P.Small M) (ht : M ≤ 2^e)
    (s : Finset (I ⊕ K)) (j : ℕ) (le : j ≤ cutoff I K M) :
    (P.box M s j).Height (2^boxBits (Fintype.card (I ⊕ K)) (Fintype.card K)
      (Fintype.card (Index I K ⊕ K)) e) := by
  let n := Fintype.card K
  let r := Fintype.card (Index I K ⊕ K)
  let q := queryBits (Fintype.card (I ⊕ K)) n e
  have mag := magnitude_le I K ht le
  have det : boxScale I K M j ≤ 2^(Gram.detBits r n q+1) := by
    have d : denLimit (Index I K) K (magnitude I K M j) ≤ 2^Gram.detBits r n q :=
      Gram.limit_le r n q mag
    have one : 1 ≤ 2^Gram.detBits r n q := one_le_pow₀ (by decide)
    unfold boxScale
    rw [pow_succ]
    omega
  have cap : boxScale I K M j * magnitude I K M j ≤ 2^(Gram.detBits r n q+1+q) := by
    rw [pow_add _ (Gram.detBits r n q+1)]
    exact Nat.mul_le_mul det mag
  have h := P.box_height size s j
  have big := (Nat.cast_le (α := ℤ)).mpr cap
  exact ⟨fun i k => (h.1 i k).trans big,fun i => (h.2 i).trans big⟩

end Polylog.Exact.Faces.Program
