import Polylog.Sheet

/-! A failed level leaves one exclusion on the supplier. Its witness
is just a position on the old tape. The failed solve is never replayed
when comparing a later observation to a journal entry. -/
namespace Polylog.Fund.Tape
open Motion Shared Work Finset
variable {V : Type} (t : Tape V) (b : ℕ) (z : ℚ) (i : ℕ)

def apart (x : Matrix V) :=
  ¬ (∑ u ∈ t.Y i, ∑ v ∈ t.Y i, (x u v-t.f i (u,v))^2) ≤ (b:ℚ)^2*z^2/10000

def blocks (G : Graph V) (B : ℚ) (W : Finset V) (Q : Net V) :=
  ∀ x, Q.model G B W 1 x → t.apart b z i x

structure Continues (u : Tape V) : Prop where
  length : t.N ≤ u.N
  sets : ∀ i ≤ t.N, u.Y i = t.Y i
  values : ∀ i ≤ t.N, u.f i = t.f i
  clocks : ∀ i ≤ t.N, u.clock i = t.clock i

variable {t b z i} {G : Graph V} {B : ℚ} {W R : Finset V} {Q T : Net V}

theorem blocks.keep {u : Tape V} (h : t.blocks b z i G B W Q) (le : i ≤ t.N)
    (e : t.Continues u) (step : Net.Step G B W Q R T) : u.blocks b z i G B R T := by
  intro x hx
  unfold apart
  rw [e.sets i le,e.values i le]
  exact h x (step.keep _ _ hx)

theorem depart {L : ℕ} (h : Feed G B t.Y t.f t.N t.clock t.error)
    (le : i ≤ t.N) (hl : 0 < L) (hb : 0 < b) (hz : 0 < z)
    (small : 2^L*t.error ≤ allowance b z L)
    (no : t.apart b z i (fun u v => t.f t.N (u,v))) :
    tag t.clock t.Y b z L i < tag t.clock t.Y b z L t.N := by
  have pos : 0 < allowance b z L := by unfold allowance; positivity
  have bp : (0:ℚ) < b := by exact_mod_cast hb
  have mono := h.trace.mono i t.N le le_rfl
  have sub := card_le_card (h.grows i t.N le le_rfl)
  apply lt_of_le_of_ne (stamp_mono pos bp mono sub)
  intro same
  have close := (same_stamp pos bp (h.trace.nonneg _ le) mono sub same).1
  have step := h.trace.step i t.N le le_rfl
  rw [energy,sum_product] at step
  have one : (1:ℚ) ≤ L := by exact_mod_cast hl
  have bound : allowance b z L ≤ (b:ℚ)^2*z^2/10^10 := by
    unfold allowance
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    nlinarith
  have err : t.error ≤ 2^L*t.error := le_mul_of_one_le_left h.trace.en (one_le_pow₀ (by norm_num))
  apply no
  exact step.trans (by linarith only [close,bound,err,small,
    show 0 ≤ (b:ℚ)^2*z^2 by positivity])

end Polylog.Fund.Tape
