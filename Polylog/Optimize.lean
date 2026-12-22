import Polylog.Form
import Polylog.Enroll

namespace Polylog.Shared.Form
open Motion Finset
variable {V J : Type} (A : Form V J)

/-- A finite sequence of calls to the optimization LP. Each active
query keeps its own strengthened system. -/
structure Run where
  N : ℕ
  m : ℕ
  Y : ℕ → Finset V
  n : ℕ → ↥A.I → ℕ
  K : ℕ → ↥A.I → System V
  x : ℕ → Vector V J
  q : ℕ → Vector V J

namespace Run
variable {A} (U : Run A)
def stream : Stream (V × J × V) where
  N := U.N
  m := U.m
  d := (U.Y U.N).card * (A.I.card * (U.Y U.N).card)
  S i := U.Y i ×ˢ (A.I ×ˢ U.Y i)
  K i := A.space (U.Y i) (U.K i)
  f := U.x
  q := U.q

structure Valid : Prop where
  pos : 0 < U.m
  grows : ∀ i j, i ≤ j → j ≤ U.N → U.Y i ⊆ U.Y j
  built : ∀ i ≤ U.N, ∀ k, Built A.G A.B (U.Y i) (U.K i k) (U.n i k)
  keep : ∀ i j, i ≤ j → j ≤ U.N → ∀ k e, U.K j k 1 e → U.K i k 1 e
  opt : ∀ i ≤ U.N, Grid.Opt (U.Y i ×ˢ (A.I ×ˢ U.Y i)) U.m
    (A.space (U.Y i) (U.K i)) (fun _ => 0) (U.x i) (U.q i)

variable {U} (h : U.Valid)
include h

theorem Valid.checked : U.stream.Valid := by
  refine ⟨h.pos,?_,?_,h.opt,fun i j ij e => nested (h.grows i j ij e) (h.keep i j ij e),
    fun i hi _ p _ q => midpoint (h.built i hi) p q⟩
  · intro i hi
    have le := card_le_card (h.grows i U.N hi le_rfl)
    simp only [stream,card_product]
    exact Nat.mul_le_mul le (Nat.mul_le_mul_left _ le)
  · intro i j ij hj
    have sub := h.grows _ _ ij hj
    exact product_subset_product sub (product_subset_product (Subset.refl _) sub)

theorem Valid.read (nn : 0 ≤ A.E) {i : ℕ} (hi : i ≤ U.N) :
    A.Meets (U.Y i) (U.K i) (U.x i) (A.shared (U.x i)) :=
  canonical nn (h.built _ hi) (h.opt _ hi).mem

theorem Valid.rows {b L : ℕ} {z : ℚ}
    (old : A.T ⊆ U.Y 0) (p : Period U.Y U.N b z L U.stream.clock U.stream.error) :
    Segment A.T (A.I ×ˢ A.T) U.x U.N b z L U.stream.error U.stream.clock := by
  refine p.segment h.checked.trace old ?_
  intro i hi
  have sub := old.trans (h.grows 0 i (Nat.zero_le _) hi)
  exact product_subset_product sub (product_subset_product (Subset.refl _) sub)

end Run
end Polylog.Shared.Form

namespace Polylog.Anchor.Table
open Shared Motion
variable {V : Type} [DecidableEq V] {F : Scene V} {G : Graph V} {B : ℚ}
    (A : Table V) (p : F.Valid G B)
def form : Form V (V × V) :=
  ⟨G,B,A.pairs F,A.issue p,F.Y₀,F.d₀,F.radius/4096,F.b⟩

/-- Both arrays are recomputed by entrywise maximum. No coordinate
of either array appears in the objective. -/
theorem of_optimizers {L : ℕ} (U : Form.Run (A.form p)) (ok : U.Valid)
    (beginSet : F.Y₀ ⊆ U.Y 0) (endSet : F.Y = U.Y U.N)
    (period : Period U.Y U.N (Quota.threshold A.K) A.width L U.stream.clock U.stream.error)
    (moved : F.Motion) (quota : A.H*A.K ≤ A.s) (width : A.width ≤ 1)
    (mark : F.b = Quota.threshold A.K)
    (N : A.N = U.N) (path : A.path = U.x)
    (start : A.t₀ = (A.form p).shared (U.x 0)) (stop : A.t = (A.form p).shared (U.x U.N)) :
    A.Valid F G B := by
  have pos : 0 ≤ (A.form p).E := by
    change 0 ≤ F.radius/4096
    have := p.pos
    unfold Scene.radius
    positivity
  have first := ok.read pos (Nat.zero_le _)
  have last := ok.read pos le_rfl
  refine ⟨p,moved,quota,width,mark,?_,⟨L,U.stream.error,U.stream.clock,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [start]
    exact first.trial
  · rw [path,N]
    exact ok.rows beginSet period
  · rw [stop,endSet]
    exact last.budget
  · intro i hi
    unfold metric
    rw [endSet,path,N]
    exact (ok.built U.N le_rfl ⟨i,hi⟩).basic (last.kept _)
  · intro i hi
    unfold metric
    rw [path,N]
    have s := (last.sep ⟨i,hi⟩).1
    rw [mul_one] at s
    exact s
  · intro i hi
    unfold metric
    rw [path,start]
    exact first.link _ hi
  · intro i hi
    unfold metric
    rw [path,N,stop]
    exact last.link _ hi

end Polylog.Anchor.Table

