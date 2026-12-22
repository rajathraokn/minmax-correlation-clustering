import Polylog.Picker
import Polylog.Execute

/-! A table stores a joint LP history for one level. Its column
indices are pairs of anchor centers. All movement flags and the
exceptional domain are computed once for the whole table. -/
namespace Polylog.Anchor
open Finset Shared
variable {V : Type} [DecidableEq V]

structure Table (V : Type) where
  N : ℕ
  K : ℕ
  s : ℕ
  H : ℕ
  slots : ℕ
  width : ℚ
  pos : 0 < width
  fit : 12*width*slots = 1
  t₀ : Matrix V
  t : Matrix V
  path : ℕ → V × ((V × V) × V) → ℚ

namespace Table
variable (A : Table V) (F : Scene V)

def pairs :=
  (F.anchors ×ˢ F.anchors).filter fun p =>
    (F.localSet p.1).card ≤ A.s ∧ p.2 ∈ F.tests p.1

def metric (i : ℕ) (p : V × V) (x y : V) := A.path i (x,p,y)

def shifted :=
  Motion.marked F.Y₀ (A.pairs F ×ˢ F.Y₀) A.path A.N (Quota.threshold A.K) A.width

def costly := marks F.Y₀ (F.radius/4096) F.b F.d₀ A.t₀
def exceptions := F.exc ∪ A.costly F ∪ A.shifted F

/-- Only the coordinates of the queries on the fixed baseline are
needed in the movement inequality. The objective may have more terms. -/
structure Valid (G : Graph V) (B : ℚ) : Prop where
  old : F.Valid G B
  moved : F.Motion
  quota : A.H*A.K ≤ A.s
  width : A.width ≤ 1
  mark : F.b = Quota.threshold A.K
  trial : Trial F.Y₀ (F.radius/4096) F.b F.d₀ A.t₀
  epoch : ∃ L η c, Motion.Segment F.Y₀ (A.pairs F ×ˢ F.Y₀) A.path A.N
    (Quota.threshold A.K) A.width L η c
  budget : Basic G B F.Y 1 A.t
  test : ∀ i ∈ A.pairs F, Basic G B F.Y 1 (A.metric A.N i)
  sep : ∀ i ∈ A.pairs F, 9/10 ≤ mean (F.A i.1) (F.A i.2) (A.metric A.N i)
  base : ∀ i ∈ A.pairs F, ∀ u v, 128*(F.radius/4096)*A.metric 0 i u v ≤ A.t₀ u v
  link : ∀ i ∈ A.pairs F, ∀ u v, 128*(F.radius/4096)*A.metric A.N i u v ≤ A.t u v

variable {A F} {G : Graph V} {B : ℚ} (p : A.Valid F G B)
include p

theorem Valid.capacity :
    2*(A.exceptions F).card ≤ A.K ∧ 2*A.H*(A.exceptions F).card ≤ A.s := by
  obtain ⟨_,_,_,seg⟩ := p.epoch
  have move : 100*(A.shifted F).card ≤ Quota.threshold A.K := seg.few
  have fee : 100*(A.costly F).card ≤ Quota.threshold A.K := by
    have tr := p.trial
    unfold costly
    rw [p.mark] at tr ⊢
    exact Quota.shared (by unfold Scene.radius; have := p.old.pos; positivity) tr
  have old : 100*F.exc.card ≤ 2*Quota.threshold A.K := by
    have cnt := p.old.count
    rw [p.mark] at cnt
    exact_mod_cast (show 100*(F.exc.card:ℚ) ≤ 2*Quota.threshold A.K by linarith)
  have bound : 2*(A.exceptions F).card ≤ A.K := by
    have := (Quota.parameters A.K).2.2
    have u := card_union_le F.exc (A.costly F)
    have v := card_union_le (F.exc ∪ A.costly F) (A.shifted F)
    unfold exceptions
    omega
  exact ⟨bound,by rw [mul_comm 2 A.H,mul_assoc]
                  exact (Nat.mul_le_mul_left A.H bound).trans p.quota⟩

theorem Valid.stable {v : V} (hv : v ∈ F.Y) (reg : v ∉ A.exceptions F)
    {i : V × V} (hi : i ∈ A.pairs F) :
    ∑ u ∈ F.Y₀, (A.metric A.N i v u-A.metric 0 i v u)^2 ≤ F.b*A.width^2/10000 := by
  have old : v ∉ F.exc := fun he => reg (mem_union_left _ (mem_union_left _ he))
  have ok : v ∉ A.shifted F := fun he => reg (mem_union_right _ he)
  rw [p.mark]
  exact Motion.slice (p.old.present _ hv old) ok hi le_rfl

end Table
end Polylog.Anchor
