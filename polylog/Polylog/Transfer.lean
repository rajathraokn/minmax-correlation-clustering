import Polylog.Systems

/-! A failed search is transferred in one operation. The total
number of transferred blocks is the sum of child counts plus one
per query. No system is substituted into another one's matrix. -/
namespace Polylog.Shared
open Finset
variable {V I : Type}

theorem Basic.restrict {G : Graph V} {B m : ℚ} {Y Z : Finset V} {d : Matrix V}
    (p : Basic G B Y m d) (sub : Z ⊆ Y) : Basic G B Z m d := by
  obtain ⟨nm,box,diag,sym,tri,pay⟩ := p
  refine ⟨nm,box,fun u hu => diag u (sub hu),fun u hu v hv => sym u (sub hu) v (sub hv),
    fun u hu v hv w hw => tri u (sub hu) v (sub hv) w (sub hw),?_⟩
  intro u hu
  exact le_trans (sum_le_sum_of_subset_of_nonneg sub fun v _ _ =>
    mul_nonneg (G.pos_nn _ _) (box u v).1) (pay u (sub hu))

structure Packet (V I : Type) where
  query : I → Query V
  body : I → System V
  amount : I → ℕ
  order : List I

namespace Packet
variable (A : Packet V I)
def install (K : System V) : List I → System V
  | [] => K
  | i :: l => fun m x => install K l m x ∧ retain (A.query i) (A.body i) m x

def transfer (K : System V) := A.install K A.order
def added (l : List I) := (l.map fun i => A.amount i + 1).sum

structure Valid (G : Graph V) (B : ℚ) (Z : Finset V) : Prop where
  cover : ∀ i, i ∈ A.order
  unique : A.order.Nodup
  left : ∀ i, (A.query i).A ⊆ Z
  right : ∀ i, (A.query i).D ⊆ Z
  built : ∀ i, Built G B Z (A.body i) (A.amount i)

variable {A} {K : System V} {n : ℕ} {Z Y : Finset V} {G : Graph V} {B : ℚ}

theorem install_iff {l : List I} {m : ℚ} {x : Matrix V} :
    A.install K l m x ↔ K m x ∧ ∀ i ∈ l, retain (A.query i) (A.body i) m x := by
  induction l with
  | nil => simp [install]
  | cons i l ih =>
    simp only [install,ih,List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

theorem Valid.built_transfer (p : A.Valid G B Z)
    (base : Built G B Y K n) (sub : Z ⊆ Y) :
    Built G B Y (A.transfer K) (n+A.added A.order) := by
  suffices ∀ l, Built G B Y (A.install K l) (n+A.added l) from this _
  intro l
  induction l with
  | nil => simpa [install,added] using base
  | cons i l ih =>
    have child := Built.add sub (A.query i) (p.left i) (p.right i) ih (p.built i)
    rw [show n+A.added (i::l) = n+A.added l + A.amount i + 1 by
      simp only [added,List.map_cons,List.sum_cons]; omega]
    exact child

theorem Valid.transfer_iff (p : A.Valid G B Z) {m : ℚ} {x : Matrix V} :
    A.transfer K m x ↔ K m x ∧ ∀ i, retain (A.query i) (A.body i) m x := by
  rw [transfer,install_iff]
  exact ⟨fun h => ⟨h.1,fun i => h.2 i (p.cover i)⟩,
    fun h => ⟨h.1,fun i _ => h.2 i⟩⟩

theorem Valid.retry (p : A.Valid G B Z)
    {d d₀ : Matrix V} {T : Finset V} {E b : ℚ}
    (he : 0 < E) (feasible : Basic G B Z 1 d)
    (step : ∑ u ∈ T, ∑ v ∈ T, (d u v-d₀ u v)^2 ≤ b^2*E^2/100)
    (gap : ∀ i, 128*E ≤ (A.query i).score d)
    (kept : A.transfer K 1 d) :
    Joint A.query A.body (Basic G B Z 1) T d₀ E b :=
  reuse (fun i => (p.built i).homogeneous) he feasible (fun u v => (feasible.2.1 u v).1)
    step gap (p.transfer_iff.mp kept).2

end Packet
end Polylog.Shared
