import Polylog.Optimize

/-! Three ways a partition record gets its metric history.
Only a root or a joint search needs to optimize. Both old and
window children inherit a restricted clock inequality. -/
namespace Polylog.Motion
open Finset Shared
variable {V J : Type} {G : Graph V} {B : ℚ}

structure Feed (G : Graph V) (B : ℚ) (Y : ℕ → Finset V)
    (f : ℕ → V × V → ℚ) (N : ℕ) (c : ℕ → ℚ) (η : ℚ) : Prop where
  trace : Trace (fun i => Y i ×ˢ Y i) f N c η
  grows : ∀ i j, i ≤ j → j ≤ N → Y i ⊆ Y j
  budget : ∀ i ≤ N, Basic G B (Y i) 1 (fun u v => f i (u,v))

structure RootRun (V : Type) where
  N : ℕ
  m : ℕ
  n : ℕ → ℕ
  K : ℕ → System V
  x : ℕ → V × V → ℚ
  q : ℕ → V × V → ℚ

namespace RootRun
variable (U : RootRun V)
def stream (G : Graph V) (B : ℚ) : Stream (V × V) where
  N := U.N
  m := U.m
  d := G.verts.card * G.verts.card
  S _ := G.verts ×ˢ G.verts
  K i := {x | Root G B (U.K i) (fun u v => x (u,v))}
  f := U.x
  q := U.q

structure Valid (G : Graph V) (B : ℚ) : Prop where
  pos : 0 < U.m
  built : ∀ i ≤ U.N, Built G B G.verts (U.K i) (U.n i)
  keep : ∀ i j, i ≤ j → j ≤ U.N → ∀ e, U.K j 1 e → U.K i 1 e
  opt : ∀ i ≤ U.N, Grid.Opt (G.verts ×ˢ G.verts) U.m
    ((U.stream G B).K i) (fun _ => 0) (U.x i) (U.q i)

variable {U} (h : U.Valid G B)
include h

theorem Valid.checked : (U.stream G B).Valid := by
  refine ⟨h.pos,fun _ _ => (card_product ..).le,fun _ _ _ _ => Subset.refl _,
    h.opt,?_,?_⟩
  · intro i j ij endTime x p
    exact ⟨h.keep i j ij endTime _ p.1,p.2⟩
  · intro i hi x p y q
    exact root_midpoint (h.built _ hi) p q

theorem Valid.feed : Feed G B (fun _ => G.verts) U.x U.N
    (U.stream G B).clock (U.stream G B).error := by
  refine ⟨h.checked.trace,fun _ _ _ _ => Subset.refl _,?_⟩
  intro i hi
  exact (h.built i hi).basic (h.opt i hi).mem.1

end RootRun

namespace Feed
variable {N n : ℕ} {Y : ℕ → Finset V} {c : ℕ → ℚ} {η : ℚ} {f : ℕ → V × V → ℚ}
    {Z : ℕ → Finset V} {t : ℕ → ℕ}

theorem old (p : Feed G B Y f N c η) (mt : Monotone t) (endTime : t n ≤ N)
    (grow : ∀ i j, i ≤ j → j ≤ n → Z i ⊆ Z j)
    (sub : ∀ i ≤ n, Z i ⊆ Y (t i)) :
    Feed G B Z (fun i => f (t i)) n (fun i => c (t i)) η := by
  refine ⟨p.trace.watch (Function.Embedding.refl _) (fun i => Z i ×ˢ Z i)
    t n mt endTime ?_,grow,fun i hi =>
    (p.budget _ ((mt hi).trans endTime)).restrict (sub i hi)⟩
  intro i hi a ha
  exact product_subset_product (sub _ hi) (sub _ hi) ha

theorem window {A : Form V J} {U : Form.Run A} (p : U.Valid)
    {k : J} (hk : k ∈ A.I) (mt : Monotone t) (endTime : t n ≤ U.N)
    (grow : ∀ i j, i ≤ j → j ≤ n → Z i ⊆ Z j)
    (sub : ∀ i ≤ n, Z i ⊆ U.Y (t i)) :
    Feed A.G A.B Z (fun i a => U.x (t i) (a.1,k,a.2)) n
      (fun i => U.stream.clock (t i)) U.stream.error := by
  let e : V × V ↪ V × J × V :=
    ⟨fun a => (a.1,k,a.2),by rintro ⟨a,b⟩ ⟨u,v⟩ h; simpa using h⟩
  refine ⟨p.checked.trace.watch e (fun i => Z i ×ˢ Z i) t n mt endTime ?_,grow,?_⟩
  · intro i hi a ha
    obtain ⟨l,r⟩ := mem_product.mp ha
    exact mem_product.mpr ⟨sub _ hi l,mem_product.mpr ⟨hk,sub _ hi r⟩⟩
  · intro i hi
    have le := (mt hi).trans endTime
    obtain ⟨s,h⟩ := (p.opt _ le).mem
    exact ((p.built _ le ⟨k,hk⟩).basic (h.kept _)).restrict (sub _ hi)

theorem scene [DecidableEq V] {K L : ℕ} {ρ : ℚ} {order : List V}
    (p : Feed G B Y f N c η)
    (hl : 0 < L) (hz : 0 < ρ) (size : (Y 0).card ≤ 2^L)
    (small : 2^L*η ≤ allowance (Quota.threshold K) ρ L)
    (same : tag c Y (Quota.threshold K) ρ L 0 = tag c Y (Quota.threshold K) ρ L N)
    (ord : ∀ u, u ∈ order ↔ u ∈ Y 0) :
    let F := Anchor.observed (Y 0) (Y N) order f N K ρ
    F.Valid G B ∧ F.Motion :=
  Anchor.scene_of_tag ⟨hl,(Quota.parameters K).1,hz,p.grows,size,small,same⟩ p.trace
    ord (p.budget _ (Nat.zero_le _)) (p.budget _ le_rfl)

end Feed
end Polylog.Motion
