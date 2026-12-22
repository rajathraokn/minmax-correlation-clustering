import Polylog.Envelope
import Polylog.Period

/-! The projected joint search keeps only query coordinates in
the objective. A shared array is an ordinary epigraph witness.
Its canonical replacement is computed after optimization. -/
namespace Polylog.Shared
open Finset
variable {V J : Type}

structure Form (V J : Type) where
  G : Graph V
  B : ℚ
  I : Finset J
  Q : ↥I → Query V
  T : Finset V
  d : Matrix V
  E : ℚ
  b : ℚ

namespace Form

abbrev Vector (V J : Type) := V × J × V → ℚ
def atPair (x : Vector V J) (i : J) : Matrix V := fun u v => x (u,i,v)
variable (A : Form V J) (Y : Finset V) (K : ↥A.I → System V)

def shared (x : Vector V J) := envelope A.I (128*A.E) (atPair x)

structure Meets (x : Vector V J) (t : Matrix V) : Prop where
  budget : Basic A.G A.B Y 1 t
  trial : Trial A.T A.E A.b A.d t
  kept : ∀ i, K i 1 (atPair x i.val)
  sep : ∀ i, (A.Q i).distinguished 1 (atPair x i.val)
  link : ∀ i ∈ A.I, ∀ u v, 128*A.E*atPair x i u v ≤ t u v

def space : Set (Vector V J) := {x | ∃ t, A.Meets Y K x t}

theorem feasible_iff :
    (A.space Y K).Nonempty ↔ Joint A.Q K (Basic A.G A.B Y 1) A.T A.d A.E A.b := by
  constructor
  · rintro ⟨x,t,h⟩
    exact ⟨t,h.budget,h.trial,fun i =>
      ⟨_,h.kept i,h.sep i,h.link _ i.property⟩⟩
  · rintro ⟨t,basic,trial,w⟩
    classical
    choose e he using w
    let x : Vector V J := fun p =>
      if h : p.2.1 ∈ A.I then e ⟨_,h⟩ p.1 p.2.2 else 0
    have eq (i : ↥A.I) : atPair x i.val = e i := by
      funext u v
      simp only [atPair,x,dite_eq_left i.property]
    refine ⟨x,t,basic,trial,?_,?_,?_⟩
    · intro i
      rw [eq]
      exact (he i).1
    · intro i
      rw [eq]
      exact (he i).2.1
    · intro i hi
      rw [eq ⟨i,hi⟩]
      exact (he ⟨i,hi⟩).2.2

variable {A Y K} {x y : Vector V J} {t s : Matrix V}

theorem nested {Z : Finset V} {H : ↥A.I → System V} (sub : Y ⊆ Z)
    (keep : ∀ i e, H i 1 e → K i 1 e) : A.space Z H ⊆ A.space Y K := by
  rintro x ⟨t,h⟩
  exact ⟨t,h.budget.restrict sub,h.trial,fun i => keep i _ (h.kept i),h.sep,h.link⟩

theorem midpoint {n : ↥A.I → ℕ} (ok : ∀ i, Built A.G A.B Y (K i) (n i))
    (p : x ∈ A.space Y K) (q : y ∈ A.space Y K) :
    (fun a => (x a+y a)/2) ∈ A.space Y K := by
  obtain ⟨t,h⟩ := p
  obtain ⟨s,g⟩ := q
  refine ⟨mix t s,h.budget.mix_mem g.budget,h.trial.mix_mem g.trial,
    fun i => (ok i).midpoint (h.kept i) (g.kept i),fun i => Query.mix_mem (h.sep i) (g.sep i),?_⟩
  intro i hi u v
  have ht := h.link i hi u v
  have hs := g.link i hi u v
  unfold mix atPair at *
  linarith only [ht,hs]

theorem canonical {n : ↥A.I → ℕ} (nn : 0 ≤ A.E)
    (ok : ∀ i, Built A.G A.B Y (K i) (n i)) (p : x ∈ A.space Y K) :
    A.Meets Y K x (A.shared x) := by
  obtain ⟨t,h⟩ := p
  have fine (i) (hi : i ∈ A.I) : Basic A.G A.B Y 1 (atPair x i) :=
    (ok ⟨i,hi⟩).basic (h.kept _)
  obtain ⟨pay,trial⟩ := envelope_from_slack (by positivity) fine h.budget.2.1
    h.budget.2.2.2.2.2 h.trial h.link
  exact ⟨pay,trial,h.kept,h.sep,fun i hi => envelope_ge _ _ _ hi⟩

end Form
end Polylog.Shared

