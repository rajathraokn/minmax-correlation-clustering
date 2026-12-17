import CorrelationClustering.AstraWindowSum
import CorrelationClustering.AstraBinaryRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

def windowBill (xs : List V) (d : V → V → ℚ) (S : Finset V) (K Z k M : ℕ) :=
  let m := (count K Z).1
  let scale := (scaleWord k Z).1
  let u := scale.1
  let pts := enumerate xs S
  let p := partition xs d pts pts.toFinset m u k m
  let U := pts.toFinset \ p.1.1.2
  (count K Z).2 + (windows xs d pts.toFinset pts.toFinset u k m m +
    passesCost xs d U scale.2.1 k k (light d U (256*u) M))

theorem windowBill_le (xs : List V) (d : V → V → ℚ) (S : Finset V) (K Z k M : ℕ)
    (hk : K ≤ xs.length+Z) :
    windowBill xs d S K Z k M ≤ (room xs d (count K Z).1 k Z)^6 := by
  let m := (count K Z).1
  obtain ⟨_,u,v,_⟩ := room_bounds xs d m k Z
  unfold m at u v
  apply le_trans _ (radial_setup xs d k K Z hk)
  unfold setup
  apply le_trans _ (Nat.le_add_right _ _)
  rw [Nat.add_mul (m+1)]
  apply Nat.add_le_add le_rfl
  exact Nat.add_le_add (windows_le _ _ _ _ _ _ _ _ (by omega))
    (passesCost_le _ _ _ _ _ _ _ (by omega))

/-- Include every possible heavy packing and every light call, even ones
the input does not visit. Child denominators are those used by Mix.execute. -/
def Covers (xs : List V) (k : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | s+1, K, Z =>
    let p := (scaleWord k Z).1
    (∀ d S M, windowBill xs d S K Z k M ≤ (room xs d (count K Z).1 k Z)^6) ∧
    Covers xs k s p.2.1 p.2.1 ∧
    ∀ Q, Covers xs k s (enumerate xs Q).toFinset.card p.2.2

theorem covers (xs : List V) (k s K Z : ℕ) (h : K ≤ xs.length+Z) : Covers xs k s K Z := by
  induction s generalizing K Z with
  | zero => trivial
  | succ s ih =>
    refine ⟨fun d S M => windowBill_le xs d S K Z k M h,ih _ _ (Nat.le_add_left _ _),?_⟩
    intro Q
    have le : (enumerate xs Q).toFinset.card ≤ xs.length :=
      (List.toFinset_card_le _).trans (List.length_filter_le _ _)
    exact ih _ _ (le.trans (Nat.le_add_right _ _))

theorem covers_root (xs : List V) (r : ℕ) (hn : 0 < xs.length) :
    let a := (startWord xs.length r).1
    Covers xs a.1 r 1 a.2 := covers xs _ _ _ _ (Nat.le_trans hn (Nat.le_add_right _ _))

#print axioms windowBill_le
#print axioms covers_root
end CorrelationClustering.Astra.Exec.Bits.Radial
