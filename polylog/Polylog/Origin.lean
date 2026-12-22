import Polylog.Visit

/-! The root supplier tape is generated directly by the LP compiler.
Only the history of retained forests is needed. -/
namespace Polylog.Fund
open Work Shared Shared.LP Motion Polylog.Units Finset

structure Origin (V : Type) where
  N : ℕ
  root : ℕ → Net V
  nets : ℕ → ℕ → V × V → Net V

namespace Origin
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (D : Origin V)

def run := mainHistory G (k / den G) D.root (chooseScale G.verts.card b).meshSize D.N
def answer := rootAnswer G (k / den G) D.root (chooseScale G.verts.card b).meshSize D.N

def sheet : Sheet V :=
  let U := run G b k D
  let W := U.stream G (k / den G)
  ⟨[],⟨fun _ => G.verts,U.x,D.N,W.clock,W.error⟩,D.nets⟩

structure Live (x : RootPoint V) : Prop where
  size : 0 < G.verts.card
  positive : 0 < b
  path : Net.Path G (k / den G) D.N (fun _ => G.verts) D.root
  query : answer G b k D = some x

attribute [local irreducible] Model.run
variable {G b k D} {x : RootPoint V} (h : Live G b k D x)
include h

theorem Live.valid : (run G b k D).Valid G (k / den G) :=
  root_history G _ _ _ _ (choose_valid h.size h.positive).mesh_pos h.path
    (by change (answer G b k D).isSome = true; rw [h.query]; rfl)

theorem Live.point : (run G b k D).x D.N = x.1 := by
  change (result (answer G b k D)).1 = x.1
  rw [h.query]
  rfl

theorem Live.ready :
    (sheet G b k D).Ready (chooseScale G.verts.card b) (Store.root G b k x)
      (Machine.plan G b k) := by
  let A := chooseScale G.verts.card b
  have scale : A.Valid := choose_valid h.size h.positive
  have size := (Frame.first_size (A := A) h.size rfl).1
  have two : 2*G.verts.card ≤ 2^A.L := Nat.le_pow_clog (by decide : 1 < 2) _
  have small := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans two
  have base := Frame.first_valid scale
  refine ⟨.root,⟨base,rfl,rfl,rfl,rfl,?_,Plan.root_scale _ scale.hl,Subset.refl _,size,two⟩,
    h.valid.feed,rfl,?_,⟨_,Scale.bound_root (A := A) small,rfl⟩,?_⟩
  · change (0:ℚ) < 1/2
    norm_num
  · exact congrArg (fun y : V × V → ℚ => fun u v => y (u,v)) h.point
  · have top := h.valid.checked.upper le_rfl
    have low := h.valid.checked.trace.nonneg 0 (Nat.zero_le _)
    have cap : G.verts.card*G.verts.card ≤ ((Frame.first A).M A)^2 := by
      rw [sq]
      exact Nat.mul_le_mul (size.trans base.capacity) (size.trans base.capacity)
    apply (sub_le_self _ low).trans
    apply top.trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap) (by norm_num : (0:ℚ) ≤ 2)

def Live.visit : Visit (chooseScale G.verts.card b) (Machine.plan G b k) (Store.root G b k x) :=
  ⟨sheet G b k D,h.ready,G.verts,D.root D.N⟩

theorem Live.start (empty : ∀ j i u, D.nets j i u = .empty) :
    h.visit.Valid Journal.start := by
  refine ⟨?_,Subset.refl _,h.path.legal le_rfl,?_,?_⟩
  · intro j a u _
    have zero : ∀ i, ((sheet G b k D).raw (chooseScale G.verts.card b)
        (Store.root G b k x) j).forest i u = .empty := fun _ => empty _ _ _
    dsimp only [Live.visit]
    simp only [zero]
    exact ⟨Built.start (G := G) (B := k / den G) _,fun i hi =>
      Net.enlarge ((h.ready.current j a).feed.grows i (i+1) (Nat.le_succ i) hi)⟩
  · have point := (h.valid.opt D.N le_rfl).mem.1
    rw [h.point] at point
    exact point
  · intro j a z mem
    exact (notMem_empty _ mem).elim

end Origin
end Polylog.Fund
