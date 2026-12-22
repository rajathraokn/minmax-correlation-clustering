import Polylog.Systems

/-! Convexity of the recursively retained systems follows by addition
and scaling. Existential witnesses are added without eliminating them. -/
namespace Polylog.Shared
open Finset
variable {V : Type}

def plus (x y : Matrix V) : Matrix V := fun u v => x u v + y u v
def Additive (K : System V) :=
  ∀ m X, K m X → ∀ n Y, K n Y → K (m+n) (plus X Y)

theorem mean_add (A B : Finset V) (x y : Matrix V) :
    mean A B (plus x y) = mean A B x + mean A B y := by
  simp only [mean,plus,sum_add_distrib,add_div]

theorem Query.score_add (i : Query V) (x y : Matrix V) :
    i.score (plus x y) = i.score x + i.score y := by
  simp only [Query.score,mean_add]
  ring

theorem retain_add {i : Query V} {K : System V} (h : Additive K) :
    Additive (retain i K) := by
  rintro a x ⟨m,X,nn,le,sc,link,⟨l,r⟩,ok⟩ b y ⟨n,Y,p,q,u,v,⟨l',r'⟩,z⟩
  refine ⟨m+n,plus X Y,add_nonneg nn p,add_le_add le q,?_,
    fun i j => add_le_add (link i j) (v i j),?_,h _ _ ok _ _ z⟩
  · rw [Query.score_add]
    exact add_le_add sc u
  · simp only [Query.distinguished,mean_add]
    constructor <;> linarith

theorem basic_add (G : Graph V) (B : ℚ) (S : Finset V) : Additive (Basic G B S) := by
  rintro m x ⟨a,b,c,d,e,g⟩ n y ⟨a',b',c',d',e',g'⟩
  refine ⟨add_nonneg a a',fun i j => ⟨add_nonneg (b i j).1 (b' i j).1,
    add_le_add (b i j).2 (b' i j).2⟩,?_,?_,?_,?_⟩
  · intro u hu
    simp [plus,c u hu,c' u hu]
  · intro u hu v hv
    simp only [plus,d u hu v hv,d' u hu v hv]
  · intro u hu v hv w hw
    unfold plus
    linarith only [e _ hu _ hv _ hw,e' _ hu _ hv _ hw]
  · intro u hu
    simp only [plus,mul_add,sum_add_distrib,add_mul]
    exact add_le_add (g u hu) (g' u hu)

variable {G : Graph V} {B : ℚ} {S : Finset V} {K : System V} {n : ℕ}

theorem Built.additive (h : Built G B S K n) : Additive K := by
  induction h with
  | start => exact basic_add G B _
  | grow _ _ ih =>
    rintro a x ⟨p,q⟩ b y ⟨u,v⟩
    exact ⟨basic_add _ _ _ _ _ p _ _ u,ih _ _ q _ _ v⟩
  | add _ _ _ _ _ _ ih child =>
    rintro a x ⟨p,q⟩ b y ⟨u,v⟩
    exact ⟨ih _ _ p _ _ u,retain_add child _ _ q _ _ v⟩

theorem Built.midpoint (h : Built G B S K n) {x y : Matrix V} (p : K 1 x) (q : K 1 y) :
    K 1 (fun u v => (x u v+y u v)/2) := by
  have a := h.homogeneous _ _ (h.additive _ _ p _ _ q) (1/2) (by norm_num)
  rw [show (1:ℚ)/2*(1+1) = 1 by norm_num] at a
  change K 1 (fun u v => 1/2*(x u v+y u v)) at a
  simpa only [one_div,div_eq_inv_mul,mul_one] using a

def Root (G : Graph V) (B : ℚ) (K : System V) (d : Matrix V) :=
  K 1 d ∧ (∀ u ∈ G.verts, G.cost d u ≤ B) ∧
  ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.hard u v → d u v = 1

theorem cost_eq_load (G : Graph V) (f : V → ℕ) (u : V) :
    G.cost (Labels.dis f) u = G.load f u := by
  refine sum_congr rfl fun v _ => ?_
  by_cases eq : f u = f v <;> simp [Labels.dis,eq]

theorem safe_reject (h : Built G B G.verts K n)
    (empty : ¬∃ d, Root G B K d) (f : V → ℕ) (feasible : G.feasible f) :
    ∃ u ∈ G.verts, B < G.load f u := by
  by_contra! low
  apply empty
  refine ⟨Labels.dis f,root_valid h f low,fun u hu => ?_,fun u hu v hv hard => ?_⟩
  · rw [cost_eq_load]
    exact low _ hu
  · simp [Labels.dis,feasible u hu v hv hard]

theorem root_midpoint (h : Built G B G.verts K n) {x y : Matrix V}
    (p : Root G B K x) (q : Root G B K y) :
    Root G B K (fun u v => (x u v+y u v)/2) := by
  refine ⟨h.midpoint p.1 q.1,fun u hu => ?_,fun u hu v hv hard => ?_⟩
  · have eq : G.cost (fun u v => (x u v+y u v)/2) u =
        (G.cost x u + G.cost y u)/2 := by
      simp only [Graph.cost,← sum_add_distrib,div_eq_mul_inv,sum_mul]
      refine sum_congr rfl fun v _ => ?_
      ring
    rw [eq]
    linarith only [p.2.1 u hu,q.2.1 u hu]
  · dsimp only
    rw [p.2.2 _ hu _ hv hard,q.2.2 _ hu _ hv hard]
    norm_num

end Polylog.Shared


