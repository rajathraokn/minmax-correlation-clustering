import CorrelationClustering.AstraMoments
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Prod

namespace CorrelationClustering.Astra
variable {V : Type*}

theorem Valid.bounded {J : Moments V} {pos : V → Finset V} {B : ℝ} {r : ℕ}
    (ok : Valid J pos B r) (top : ∀ a b, (J []).sep a b ≤ 1) (h : History V)
    (len : h.length ≤ r) (a b c d : V) : (J h).S a b c d ≤ 1 := by
  apply le_trans ((J h).le_sep a b c d)
  induction h with
  | nil => exact top a b
  | cons e h ih =>
    have short : h.length < r := len
    induction e using Sym2.ind with
    | h x y =>
      change (J (s(x,y) :: h)).sep a b ≤ 1
      rw [ok.next h short]
      exact ((J h).le_sep a b x y).trans (ih short.le)

def blank (V : Type*) : JointSep V where
  S := fun _ _ _ _ => 0
  nonneg := by intros; exact le_rfl
  swap := by intros; rfl
  symm := by intros; rfl
  self_zero := by intros; rfl
  tri := by intros; simp
  le_sep := by intros; exact le_rfl

def truncate (J : Moments V) (r : ℕ) : Moments V :=
  fun h => if h.length ≤ r then J h else blank V

theorem Valid.truncate_valid {J : Moments V} {pos : V → Finset V} {B : ℝ} {r : ℕ}
    (ok : Valid J pos B r) : Valid (truncate J r) pos B r where
  base x := by simpa [truncate] using ok.base x
  next h len a b x y := by
    have le : h.length + 1 ≤ r := len
    simpa [truncate,le,len.le] using ok.next h len a b x y
  joint h len a b x := by simpa [truncate,len.le] using ok.joint h len a b x

variable [Fintype V] [DecidableEq V]

/-- Enumerate ordered histories. A pair may repeat and loops are allowed. -/
def histories (V : Type*) [Fintype V] [DecidableEq V] : ℕ → Finset (History V)
  | 0 => {[]}
  | r+1 => insert [] (((Finset.univ : Finset (V × V)) ×ˢ histories V r).image
      (fun p => s(p.1.1,p.1.2) :: p.2))

theorem histories_spec (r : ℕ) (h : History V) : h ∈ histories V r ↔ h.length ≤ r := by
  induction r generalizing h with
  | zero => simp [histories]
  | succ r ih =>
    cases h with
    | nil => simp [histories]
    | cons e l =>
      induction e using Sym2.ind with
      | h a b =>
        rw [histories,Finset.mem_insert,List.length_cons,Nat.succ_le_succ_iff]
        constructor
        · rintro (h | h)
          · contradiction
          obtain ⟨⟨⟨x,y⟩,t⟩,mem,e⟩ := Finset.mem_image.mp h
          have same : t = l := (List.cons.inj e).2
          exact same ▸ (ih t).mp (Finset.mem_product.mp mem).2
        · exact fun hl => Or.inr (Finset.mem_image.mpr
            ⟨((a,b),l),Finset.mem_product.mpr ⟨Finset.mem_univ _,(ih l).mpr hl⟩,rfl⟩)

theorem histories_card (r : ℕ) : (histories V r).card ≤ (Fintype.card V ^ 2 + 1)^r := by
  induction r with
  | zero => simp [histories]
  | succ r ih =>
    rw [histories,pow_succ]
    refine le_trans (Finset.card_insert_le _ _) (le_trans (Nat.add_le_add_right Finset.card_image_le 1) ?_)
    rw [Finset.card_product,Finset.card_univ,Fintype.card_prod]
    have one : 1 ≤ (Fintype.card V ^ 2 + 1)^r := Nat.one_le_pow _ _ (by omega)
    rw [mul_add,mul_one,mul_comm _ (Fintype.card V ^ 2),← sq (Fintype.card V)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) one

#print axioms Valid.bounded
#print axioms Valid.truncate_valid
#print axioms histories_spec
#print axioms histories_card
end CorrelationClustering.Astra
