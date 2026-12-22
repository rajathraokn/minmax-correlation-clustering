import Polylog.Frozen

/-! A frozen branch stores data and pointers to other branches.
One child per old level or admissible window suffices for every
subdomain that the extractor could ask for. No task is supplied. -/
namespace Polylog.Fund
open Anchor Shared Finset
variable {V : Type} [DecidableEq V]

structure Page (V : Type) where
  T : Series V
  τ : ℚ
  A : ℕ → Table V

inductive Blueprint (V : Type)
  | leaf
  | branch (D : Page V) (old : ℕ → Blueprint V)
      (fresh : ℕ → V → V → ℕ → Blueprint V)

namespace Blueprint
variable (P : Plan V)

def task : Blueprint V → Finset V → Task V
  | .leaf, _ => done
  | .branch D old fresh, X =>
    let M : Machine V := ⟨D.T,D.τ,D.A,fun j => task (old j),
      fun j c v k => task (fresh j c v k)⟩
    (M.record P X).run

def assemble (D : Page V) (old : ℕ → Blueprint V)
    (fresh : ℕ → V → V → ℕ → Blueprint V) : Machine V :=
  ⟨D.T,D.τ,D.A,fun j => (old j).task P,fun j c v k => (fresh j c v k).task P⟩

def blank (D : Page V) : Machine V :=
  ⟨D.T,D.τ,D.A,fun _ _ => done,fun _ _ _ _ _ => done⟩

theorem valid {D : Page V} (old fresh) (h : (blank D).Valid P) :
    (assemble P D old fresh).Valid P :=
  ⟨h.size,h.depth,h.scale,h.verts,h.series,h.table,h.next,h.capacity,h.radius,h.slots,h.padded⟩

inductive Checked : Blueprint V → ℕ → Finset V → Matrix V → ℚ → Prop
  | leaf {m Y d τ} (small : ∀ u ∈ Y, ∀ v ∈ Y, d u v < τ) :
      Checked .leaf m Y d τ
  | branch {D : Page V} {old fresh} (page : (blank D).Valid P)
      (prior : ∀ j, D.T.active j → j < D.T.m →
        Checked (old j) (D.T.m-(j+1)) ((D.A j).exceptions (D.T.F j) ∩ D.T.Y)
          D.T.d ((D.T.F j).radius/65536))
      (windows : ∀ j, D.T.active j → ∀ c ∈ (D.T.F j).anchors,
        ((D.T.F j).localSet c).card ≤ (D.A j).s →
        let F := D.T.F j
        let A := D.A j
        let W := A.bank F c
        ∀ i : Table.Index F c × ℕ, i.2 < W.count →
          W.H*(W.domain (A.exceptions F) i).card ≤ W.s →
          Checked (fresh j c ((opponents F c).get i.1) i.2)
            P.J (W.domain (A.exceptions F) i) (A.metric A.N (Table.pair F c i.1))
            (W.width/4)) :
      Checked (.branch D old fresh) D.T.m D.T.Y D.T.d D.τ

variable {P} {a : Blueprint V} {m : ℕ} {Y : Finset V} {d : Matrix V} {τ : ℚ}

theorem Checked.compile (h : Checked P a m Y d τ) :
    ∀ X ⊆ Y, Program P (a.task P X) (reserve X (2^m)) X d τ := by
  induction h with
  | leaf small =>
    intro X sub
    rw [task]
    exact .leaf (fun u hu v hv => small u (sub hu) v (sub hv))
  | @branch D old fresh page _ _ io iw =>
    intro X sub
    rw [task]
    apply (valid P old fresh page).compile sub
    constructor
    · intro j live lt U left right _
      exact io j live lt U (subset_inter left right)
    · intro j live c hc reg
      exact iw j live c hc reg

def extract (P : Plan V) (D : Blueprint V) := (D.task P P.G.verts initial).1

theorem success {K : System V} {n : ℕ}
    (ok : Built P.G P.B P.G.verts K n) (root : Root P.G P.B K d)
    (h : Checked P a P.J P.G.verts d (1/2)) :
    Success P (extract P a) :=
  ⟨_,K,n,d,ok,root,h.compile _ (Subset.refl _),rfl⟩

end Blueprint
end Polylog.Fund
