import CorrelationClustering.AstraForm
import Mathlib.Data.List.ProdSigma

/-! Executable Kruskal scan and rational updates to the joint separation array. -/
namespace CorrelationClustering.Astra.LP
variable {V : Type*}

def distance (w : Col V → ℚ) (a b : V) := w ([],a,b,a,b)

/-- The minimum is symmetric even on unchecked input. The two orientations
have the same value for every feasible array. -/
def probability (w : Col V → ℚ) : Sym2 V → ℚ :=
  Sym2.lift ⟨fun a b => min (distance w a b) (distance w b a),fun _ _ => min_comm _ _⟩

def update (w : Col V → ℚ) (F : Finset (Sym2 V)) (K : ℕ) : Col V → ℚ :=
  fun ⟨h,a,b,c,d⟩ => (w (h,a,b,c,d) +
    ∑ e ∈ F, w (h ++ [e],a,b,c,d) / probability w e) / K

variable {J : Moments V} {w : Col V → ℚ} {r : ℕ}

theorem distance_eq (eq : Realizes J (fun c => w c) r) (a b : V) :
    (distance w a b : ℝ) = (J []).sep a b :=
  (eq [] (Nat.zero_le _) a b a b).symm

theorem probability_eq (eq : Realizes J (fun c => w c) r) (e : Sym2 V) :
    (probability w e : ℝ) = (J []).edgeSep e := by
  induction e using Sym2.ind with
  | h a b =>
    simp only [probability,JointSep.edgeSep,Sym2.lift_mk]
    have same : distance w a b = distance w b a := by
      have h : (distance w a b : ℝ) = distance w b a := by
        rw [distance_eq eq,distance_eq eq,JointSep.sep_comm]
      exact_mod_cast h
    rw [← same,min_self,distance_eq eq]

theorem update_eq (eq : Realizes J (fun c => w c) (r+1)) (F : Finset (Sym2 V)) (K : ℕ) :
    Realizes (J.mix F K (Nat.cast_nonneg _)) (fun c => update w F K c) r := by
  intro h len a b c d
  simp only [update,Moments.mix,Moments.avg,List.append_nil]
  push_cast
  rw [eq h (by omega)]
  congr 2
  apply Finset.sum_congr rfl
  intro e _
  rw [eq (h ++ [e]) (by simp [len]),probability_eq eq]

variable [DecidableEq V]

def pairs (w : Col V → ℚ) (qs : List V) :=
  (qs.product qs).mergeSort (fun x y => decide (distance w x.1 x.2 ≤ distance w y.1 y.2))

def tree (w : Col V → ℚ) (qs : List V) := (kruskal (pairs w qs) ∅ id).1

theorem tree_spec (eq : Realizes J (fun c => w c) r) (qs : List V) (ne : qs.toFinset.Nonempty) :
    ∃ T : BottleneckTree (J []) qs.toFinset, T.edges = tree w qs := by
  let ps := pairs w qs
  have mem (q : V × V) : q ∈ ps ↔ q.1 ∈ qs.toFinset ∧ q.2 ∈ qs.toFinset := by
    obtain ⟨a,b⟩ := q
    unfold ps pairs
    rw [(List.mergeSort_perm _ _).mem_iff]
    simp
  have sorted : ps.Pairwise (fun a b => (J []).sep a.1 a.2 ≤ (J []).sep b.1 b.2) := by
    unfold ps pairs
    refine (List.sorted_mergeSort ?_ ?_ _).imp ?_
    · intro a b c ab bc
      simp only [decide_eq_true_eq] at ab bc ⊢
      exact ab.trans bc
    · intro a b; simpa using le_total _ _
    · intro a b h
      rw [← distance_eq eq,← distance_eq eq]
      simpa using h
  have spec := kruskal_spec (J []) qs.toFinset ps ∅ id (fun q h => (mem q).mp h)
    sorted (kruskalInv_init _) (by simp)
  refine ⟨⟨tree w qs,?_,?_⟩,rfl⟩
  · have card := spec.1.card
    have pos := (ne.image (kruskal ps ∅ id).2).card_pos
    change (kruskal ps ∅ id).1.card + 1 ≤ _
    omega
  · intro a ha b hb
    obtain ⟨es,path,bound⟩ := spec.2.2 (a,b) ((mem _).mpr ⟨ha,hb⟩)
    obtain ⟨fs,short,nd,sub⟩ := path.shorten
    exact ⟨fs,short,nd,fun e he => bound e (sub e he)⟩

/-- Rational child coefficients are valid for one fewer level. The same
tree is used for the diameter guarantee, regardless of ties. -/
theorem child_spec {pos : V → Finset V} {B : ℝ} (hb : 0 ≤ B)
    (ok : Valid J pos B (r+1)) (eq : Realizes J (fun c => w c) (r+1))
    (qs : List V) (ne : qs.toFinset.Nonempty) :
    let Q := qs.toFinset
    let F := tree w qs
    ∃ A : Moments V, Valid A pos B r ∧ Realizes A (fun c => update w F Q.card c) r ∧
      ∀ a ∈ Q, ∀ b ∈ Q, ∀ u v : V, ∀ R : ℝ, 0 < R →
        (J []).sep u a ≤ 2*R → (J []).sep v b ≤ 2*R →
        (A []).sep u v < 1 / (2 * Q.card) → (J []).sep u v < 32*R := by
  intro Q F
  obtain ⟨T,edges⟩ := tree_spec eq qs ne
  have bound : F.card + 1 ≤ Q.card := by simpa only [F,Q,edges] using T.card_le
  have hK : 0 < (Q.card : ℝ) := by exact_mod_cast ne.card_pos
  refine ⟨J.mix F Q.card (Nat.cast_nonneg _),
    Moments.mix_valid ok hb _ (by exact_mod_cast bound),update_eq eq F _,?_⟩
  intro a ha b hb' u v R hR hu hv small
  obtain ⟨es,path,nd,le⟩ := T.path a ha b hb'
  rw [Moments.mix_distance ok] at small
  exact (J []).diameter_transfer path nd le hR hK hu hv (by rw [edges]; exact small)

#print axioms update_eq
#print axioms tree_spec
#print axioms child_spec
end CorrelationClustering.Astra.LP
