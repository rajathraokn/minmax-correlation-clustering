import CorrelationClustering.AstraDecodeBound

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] [Fintype ι]
variable {cmp : κ → κ → Bool × ℕ} {priceKey : ℕ}

def liveTest (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι)
    (w : Widths) (δ : ℚ) (v : κ → ℚ) :=
  let z := firstBad ks w.row A b δ v is
  (z.1.map (fun l j => (A l j : ℚ)),z.2)

/-- Share the precision and step. Compute the four widths once per visited round. -/
def liveCuts (cmp : κ → κ → Bool × ℕ) (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι)
    (δ t : ℚ) : ℕ → ℕ → Cut.State κ → ((Option (Cut.Vec κ) × ℕ) × ℕ) × ℕ
  | 0, _, _ => (((none,0),0),0)
  | k+1, i, S =>
    let w := widths (Fintype.card ι) (Fintype.card κ) M i
    let ans := liveTest ks A b is w.1 δ S.c
    match ans.1 with
    | none => (((some S.c,0),ans.2),w.2)
    | some a => if a = 0 then (((none,0),ans.2),w.2) else
        let z := decodeMove cmp ks w.1 t S a
        let next := liveCuts cmp ks A b M is δ t k (i+1) z.1.1.1
        (((next.1.1.1,z.1.1.2+next.1.1.2),next.1.2+(ans.2+z.1.2)),next.2+(w.2+z.2))

theorem liveCuts_spec (ok : KeyCost cmp priceKey) (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ)
    (is : List ι) (k i : ℕ) (S : Cut.State κ) {H : ℕ}
    (big : 512 ≤ H) (hm : Fintype.card ι ≤ H) (hp : Fintype.card κ ≤ H) (hc : M ≤ H)
    (lim : i+k ≤ H) (len : ks.length ≤ H) (all : ∀ j, j ∈ ks) (pos : 1 ≤ M)
    (small : ∀ l j, |A l j| ≤ M) (bound : ∀ l, |b l| ≤ M)
    (path : Elim.Stages ks M (Cut.separate A b (weakPrecision (Fintype.card ι)
      (Fintype.card κ) M) is) k i S) :
    let z := liveCuts cmp ks A b M is (weakPrecision (Fintype.card ι) (Fintype.card κ) M)
      (Cut.step (Fintype.card κ)) k i S
    z.1 = wordCuts ks A b M is k i S ∧ z.2 ≤ k*H^180 := by
  induction k generalizing i S with
  | zero => simp [liveCuts,wordCuts]
  | succ k ih =>
    let w := widths (Fintype.card ι) (Fintype.card κ) M i
    let q := weakPrecision (Fintype.card ι) (Fintype.card κ) M
    let t := Cut.step (Fintype.card κ)
    rw [Elim.Stages] at path
    have pay : w.2 ≤ H^178 := widths_cost (by omega : 128 ≤ H) hm hp hc (by omega)
    have pay' : w.2 ≤ H^180 := pay.trans (Nat.pow_le_pow_right (by omega) (by decide))
    have last : w.2 ≤ (k+1)*H^180 := pay'.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
    have test : liveTest ks A b is w.1 q S.c = separateWords ks A b M i is S.c := by
      unfold w
      rw [widths_eq]
      rfl
    have advance (a : Cut.Vec κ) : (decodeMove cmp ks w.1 t S a).1 = wordMove ks M i S a := by
      unfold w
      rw [widths_eq]
      exact decodeMove_eq ok all M i S a _
    dsimp only
    rw [liveCuts,wordCuts]
    unfold w q at test
    unfold w t at advance
    simp only [test,advance]
    cases hit : (separateWords ks A b M i is S.c).1 with
    | none => exact ⟨rfl,last⟩
    | some a =>
      by_cases ne : a = 0
      · simp only [if_pos ne]
        exact ⟨trivial,last⟩
      have hit' := (separateWords_spec all A b M i is S pos small bound path.1).1.symm.trans hit
      have ha : ∀ j, Width M (a j) := by
        unfold Cut.separate at hit'
        obtain ⟨l,_,rfl⟩ := Option.map_eq_some_iff.mp hit'
        exact fun j => Width.int (small l j)
      obtain ⟨cut,tail⟩ := path.2 a hit' ne
      have same : (wordMove ks M i S a).1.1 = Elim.advance ks S a := by
        rw [(wordMove_spec all M i S a path.1 cut ha).1]
        have h : Elim.Systems ks (Cut.dirBits (Fintype.card κ) M i) S.P a := cut.1
        simp only [move,vector_eq all h,Elim.advance]
      rw [← same] at tail
      have charge : (decodeMove cmp ks w.1 t S a).2 ≤ H^140 := by
        unfold w
        rw [widths_eq]
        exact (decodeMove_cost ok all M i S a _ path.1 cut ha).trans
          (decode_power big len hp hc (by omega))
      have total := (Rate.plus (by omega : 2 ≤ H) pay charge).trans
        (Nat.pow_le_pow_right (by omega) (by decide : max 178 140 + 1 ≤ 180))
      obtain ⟨eq,le⟩ := ih (i+1) (wordMove ks M i S a).1.1 (by omega) tail
      simp only [if_neg ne,eq,Nat.succ_mul k]
      exact ⟨trivial,Nat.add_le_add le total⟩

#print axioms liveCuts_spec
end CorrelationClustering.Astra.Exec.Bits
