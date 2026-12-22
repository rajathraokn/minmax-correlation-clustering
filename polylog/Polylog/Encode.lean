import Polylog.Sparse
import Polylog.Convex

/-! Compile each retained clause into ordinary affine inequalities.
The global box and link constraints range over the supplied finite
vertex type. Instantiate with Fin n for an n-vertex instance. -/
namespace Polylog.Shared.LP
open Finset Aff
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) (B : ℚ)

def base (i : ℕ) (Y : Finset V) : Rows V :=
  leRow (lit 0) (Aff.mass i) ++
  (each univ fun u => each univ fun v =>
    leRow (lit 0) (entry i u v) ++ leRow (entry i u v) (Aff.mass i)) ++
  (each Y fun u => eqRow (entry i u u) (lit 0)) ++
  (each Y fun u => each Y fun v => eqRow (entry i u v) (entry i v u)) ++
  (each Y fun u => each Y fun v => each Y fun w =>
    leRow (entry i u w) ((entry i u v).add (entry i v w))) ++
  (each Y fun u => leRow (Aff.total Y fun v => times (G.pos u v) (entry i u v))
    (times B (Aff.mass i)))

def inside (i : ℕ) (q : Query V) :=
  (average i q.A q.A).add (average i q.D q.D)

def edge (i j : ℕ) (q : Query V) : Rows V :=
  leRow (lit 0) (Aff.mass j) ++ leRow (Aff.mass j) (Aff.mass i) ++
  leRow ((average i q.A q.D).sub (times 100 (inside i q))) (Aff.mass j) ++
  (each univ fun u => each univ fun v => leRow (entry j u v) (entry i u v)) ++
  leRow (times (9/10) (Aff.mass j)) (average j q.A q.D) ++
  leRow (inside j q) (times (1/100) (Aff.mass j))

def emit : Clause V → Rows V
  | .base i Y => base G B i Y
  | .edge i j q => edge i j q

def encode (l : List (Clause V)) := l.flatMap (emit G B)

variable (z : Memory V)
theorem base_iff (i : ℕ) (Y : Finset V) :
    sat z (base G B i Y) ↔ Basic G B Y (z i).m (z i).x := by
  simp only [base,Basic,Positive,sat_append,sat_each,sat_eq,sat_le,
    eval_lit,eval_entry,eval_mass,eval_total,eval_times,eval_add,
    mem_univ,true_implies,and_assoc,mul_comm B]

theorem edge_iff (i j : ℕ) (q : Query V) :
    sat z (edge i j q) ↔ Clause.eval G B z (.edge i j q) := by
  simp only [edge,inside,Clause.eval,Query.score,Query.distinguished,sat_append,sat_each,
    sat_le,eval_lit,eval_entry,eval_mass,eval_average,eval_times,eval_add,eval_sub,
    mem_univ,true_implies,and_assoc,mul_one,div_eq_inv_mul]

theorem emit_iff (a : Clause V) :
    sat z (emit G B a) ↔ Clause.eval G B z a := by
  cases a with
  | base i Y => exact base_iff G B z i Y
  | edge i j q => exact edge_iff G B z i j q

theorem encode_iff (l : List (Clause V)) :
    sat z (encode G B l) ↔ Clause.holds G B z l := by
  constructor
  · intro h a ha
    apply (emit_iff G B z a).mp
    intro x hx
    exact h x (List.mem_flatMap.mpr ⟨a,ha,hx⟩)
  · intro h x mem
    obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp mem
    exact (emit_iff G B z a).mpr (h a ha) x hx

variable [DecidableRel G.hard]

def root : Rows V :=
  eqRow (Aff.mass 0) (lit 1) ++
  (each G.verts fun u =>
    leRow (Aff.total G.verts fun v => (times (G.pos u v) (entry 0 u v)).add
      (times (G.neg u v) ((lit 1).sub (entry 0 u v)))) (lit B)) ++
  (each G.verts fun u => each (G.verts.filter (G.hard u)) fun v =>
    eqRow (entry 0 u v) (lit 1))

omit [Fintype V] in
theorem root_iff : sat z (root G B) ↔
    (z 0).m = 1 ∧ (∀ u ∈ G.verts, G.cost (z 0).x u ≤ B) ∧
    ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.hard u v → (z 0).x u v = 1 := by
  simp only [root,sat_append,sat_each,sat_le,sat_eq,eval_lit,eval_mass,eval_total,eval_add,
    eval_times,eval_entry,eval_sub,Graph.cost,mem_filter,and_imp,and_assoc]

theorem root_compile {K : System V} {n : ℕ} (h : Built G B G.verts K n) :
    ∃ L : List (Clause V), L.length = 2*n+1 ∧ (∀ t ∈ L, t.inside (n+1)) ∧
      ∀ d, Root G B K d ↔ ∃ z : Memory V, (z 0).x = d ∧ sat z (root G B ++ encode G B L) := by
  obtain ⟨L,sz,bound,ok⟩ := Net.flatten h
  refine ⟨L,sz,bound,?_⟩
  intro d
  constructor
  · rintro ⟨p,pay,hard⟩
    obtain ⟨s,e,model⟩ := (ok _ _).mp p
    refine ⟨s,by rw [e],(sat_append ..).mpr ⟨(root_iff ..).mpr ?_,(encode_iff ..).mpr model⟩⟩
    rw [e]
    exact ⟨rfl,pay,hard⟩
  · rintro ⟨s,rfl,good⟩
    obtain ⟨top,rest⟩ := (sat_append ..).mp good
    obtain ⟨one,pay,hard⟩ := (root_iff ..).mp top
    exact ⟨(ok _ _).mpr ⟨s,by rw [← one],(encode_iff ..).mp rest⟩,pay,hard⟩

end Polylog.Shared.LP
