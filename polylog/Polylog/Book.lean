import Polylog.Reserve
import Polylog.Invoice
import Polylog.Partition

/-! A selected window earns exactly the two reserves its child needs.
The only payments consuming a reserve are those on prefix vertices.
These vertices leave on this round whatever the child answers are. -/
namespace Polylog.Fund
open Finset Windows
variable {V I : Type} [DecidableEq V]
variable (Q : Pivot V) (W : Windows V I) (Z : Finset V) (w : List (I × ℕ))

def enter (u : V) :=
  if u ∈ Q.pool Z then (w.filter ((Q.book W).member w u)).length else 0
def spend (u : V) :=
  if u ∈ Q.pool Z then passCount (Q.book W).rank u w else 0
def left (u : V) := reserve Z 1 u - spend Q W Z w u
def post (s : State V) : State V :=
  ⟨s.book.post (Q.pool Z) (Q.book W) w,s.score⟩
def fees (R : ℕ) (i : I × ℕ) := reserve (Q.child W w Z i) R

variable {Q W Z w} {P : Plan V} {s : State V} {a b : V → ℕ}

theorem exact_fees (R : ℕ)
    (matchChild : ∀ i ∈ w, ∀ v, v ∈ Q.child W w Z i ↔
      v ∈ Q.pool Z ∧ (Q.book W).member w v i = true) (u : V) :
    requests (fees Q W Z w R) w u = R * enter Q W Z w u := by
  suffices ∀ l : List (I × ℕ), (∀ i ∈ l, i ∈ w) →
      requests (fees Q W Z w R) l u =
      R * (if u ∈ Q.pool Z then (l.filter ((Q.book W).member w u)).length else 0) from
    this w (fun _ h => h)
  intro l
  induction l with
  | nil => simp [requests]
  | cons i l ih =>
    intro sub
    have eq := matchChild i (sub i (List.mem_cons_self ..)) u
    rw [requests,Pi.add_apply,ih (fun _ h => sub _ (List.mem_cons_of_mem _ h))]
    by_cases mem : u ∈ Q.pool Z <;> cases hit : (Q.book W).member w u i <;>
      simp [fees,reserve,eq,mem,hit,mul_add,add_comm]

theorem spend_le (Q : Pivot V) (W : Windows V I) (Z : Finset V) (w : List (I × ℕ)) (u : V) :
    spend Q W Z w u ≤ reserve Z 1 u := by
  unfold spend
  split
  next h => simp [reserve,(mem_filter.mp h).1,passCount]; split <;> omega
  next => exact Nat.zero_le _

theorem deposit (h : Good P s (a + reserve Z 1) b)
    (bank : (s.book.post (Q.pool Z) (Q.book W) w).Within P.G.verts P.R)
    (mem : ∀ i ∈ w, ∀ v, v ∈ Q.child W w Z i ↔
      v ∈ Q.pool Z ∧ (Q.book W).member w v i = true) :
    let r := requests (fees Q W Z w P.R) w
    Good P (post Q W Z w s) (a + left Q W Z w + r) (b + r) := by
  refine ⟨bank,h.nn,fun u hu => ?_,fun u hu => ?_⟩
  · have old := h.pays u hu
    simp only [Pi.add_apply] at old ⊢
    rw [exact_fees P.R mem]
    change s.book.payments u + spend Q W Z w u + (a u + left Q W Z w u + _) ≤
      P.R * (s.book.entries u + enter Q W Z w u + 1)
    rw [add_right_comm (s.book.entries u),mul_add]
    unfold left
    have := spend_le Q W Z w u
    omega
  · simp only [Pi.add_apply]
    rw [exact_fees P.R mem]
    change P.weight s.score u + _ ≤
      (↑(P.R * (s.book.entries u + enter Q W Z w u + 1) : ℕ) : ℚ)*P.unitCost
    rw [add_right_comm (s.book.entries u),mul_add,Nat.cast_add,Nat.cast_add]
    linarith only [h.bills u hu]

theorem release {f : I × ℕ → V → V} {τ : ℚ}
    (h : Q.Outcome W w Z f τ) :
    reserve (Rounds.rest Z (Q.side W w Z f)) 1 ≤ left Q W Z w := by
  intro u
  by_cases hu : u ∈ Rounds.rest Z (Q.side W w Z f)
  · obtain ⟨mem,no⟩ := mem_filter.mp hu
    have k : spend Q W Z w u = 0 := by
      unfold spend
      split
      next hv =>
        by_contra n
        have one : passCount (Q.book W).rank u w = 1 := by
          unfold passCount at *
          split <;> simp_all
        exact Bool.noConfusion (no.symm.trans (h.pays u hv one))
      next => rfl
    simp [reserve,hu,left,mem,k]
  · simp [reserve,hu]

end Polylog.Fund

