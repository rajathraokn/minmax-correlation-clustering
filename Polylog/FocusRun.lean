import Polylog.Executable
import Polylog.ProbeScene

/-! Only the listed vertices participate in the objective. Work on their finite subtype and keep both rational weights and the hard relation. No enumeration of the ambient type is required. -/

namespace Polylog.Exact.Induced
open Finset Polylog.Units Compile Fund
open UnitBox (Word)
open ScaleInput (node)

section
variable {V : Type} (G : Graph V)

def focus : Graph ↥G.verts where
  verts := univ
  pos i j := G.pos i.val j.val
  neg i j := G.neg i.val j.val
  hard i j := G.hard i.val j.val
  pos_nn i j := G.pos_nn i.val j.val
  neg_nn i j := G.neg_nn i.val j.val

instance focusHard [DecidableRel G.hard] : DecidableRel (focus G).hard :=
  fun i j => inferInstanceAs (Decidable (G.hard i.val j.val))

def restrict (f : V → ℕ) (u : G.verts) := f u.val

theorem feasible (f : V → ℕ) : (focus G).feasible (restrict G f) ↔ G.feasible f := by
  constructor
  · intro h u hu v hv e
    exact h ⟨u,hu⟩ (mem_univ _) ⟨v,hv⟩ (mem_univ _) e
  · intro h u _ v _ e
    exact h _ u.property _ v.property e

theorem load (f : V → ℕ) (u : G.verts) :
    (focus G).load (restrict G f) u = G.load f u.val :=
  sum_coe_sort G.verts (fun v => if f u.val = f v then G.neg u.val v else G.pos u.val v)

theorem peak (f : V → ℕ) : worst (focus G) (restrict G f) = worst G f := by
  by_cases ne : G.verts.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨u,_,e⟩ := attained (focus G) (restrict G f)
      (show (focus G).verts.Nonempty from ⟨⟨x,hx⟩,mem_univ _⟩)
    obtain ⟨v,hv,d⟩ := attained G f ⟨x,hx⟩
    apply le_antisymm
    · rw [e,load]
      exact load_le G f _ u.property
    · rw [d,← show (focus G).load (restrict G f) ⟨v,hv⟩ = G.load f v from load G f ⟨v,hv⟩]
      exact load_le (focus G) (restrict G f) _ (mem_univ _)
  · have emp : G.verts = ∅ := not_nonempty_iff_eq_empty.mp ne
    have emp' : (focus G).verts = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i _ => ne ⟨i.val,i.property⟩
    simp [worst,target,emp,emp']
end

/-! Outside the given vertex set choose label zero. Feasibility, optimality and the maximum disagreement transfer without any loss, including the empty instance. -/

section
variable {V : Type} [LinearOrder V] (G : Graph V)

def extend (g : G.verts → ℕ) (v : V) := if h : v ∈ G.verts then g ⟨v,h⟩ else 0

theorem retract (g : G.verts → ℕ) : restrict G (extend G g) = g := by
  funext u
  simp [restrict,extend,u.property]

theorem extend_feasible {g : G.verts → ℕ} (h : (focus G).feasible g) : G.feasible (extend G g) :=
  (feasible G _).mp (by rwa [retract])

theorem extend_worst (g : G.verts → ℕ) : worst G (extend G g) = worst (focus G) g := by
  rw [← peak G,retract]

theorem extend_optimum {g : G.verts → ℕ} (h : optimum (focus G) g) : optimum G (extend G g) := by
  refine ⟨extend_feasible G h.1,fun f hf => ?_⟩
  rw [extend_worst,← peak G f]
  exact h.2 _ ((feasible G f).mpr hf)

omit [LinearOrder V] in
theorem card : (focus G).verts.card = G.verts.card := by
  change (univ : Finset G.verts).card = _
  rw [card_univ,Fintype.card_coe]
end

/-! The input and output words agree in sorted vertex order. The order proof uses Finset.map_sort on the subtype embedding. The hard-neighbor list is filtered from this same order. -/

section
variable {V : Type} [LinearOrder V] (G : Graph V)

theorem order : ((focus G).verts.sort.map Subtype.val) = G.verts.sort := by
  let e := Function.Embedding.subtype (fun v => v ∈ G.verts)
  change G.verts.attach.sort.map e = _
  rw [Finset.map_sort e G.verts.attach (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)]
  exact congrArg (fun S : Finset V => S.sort (· ≤ ·)) Finset.attach_map_val

theorem labels (g : G.verts → ℕ) :
    G.verts.sort.map (extend G g) = (focus G).verts.sort.map g := by
  rw [← order G,List.map_map]
  exact congrArg (fun f => (focus G).verts.sort.map f) (retract G g)

def name (v : V) := if h : v ∈ G.verts then node (⟨v,h⟩ : G.verts) else []

theorem name_val (v : G.verts) : name G v.val = node v := by simp [name,v.property]

variable [DecidableRel G.hard]

theorem same_site (u : G.verts) :
    site (name G) G u.val = site node (focus G) u := by
  have links_eq : links (name G) G u.val = links node (focus G) u := by
    rw [links,links,listKey,listKey,← order G,List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply,weight,name_val]
    rfl
  have hard_eq : setKey (name G) (G.verts.filter (G.hard u.val)) =
      setKey node ((focus G).verts.filter ((focus G).hard u)) := by
    rw [setKey,setKey,← ProbeBits.sort_filter,← ProbeBits.sort_filter,← order G,List.filter_map]
    simp only [listKey,List.map_map,Function.comp_def,name_val]
    rfl
  rw [site,site,links_eq,hard_eq,name_val]

theorem same_input : graph (name G) G = graph node (focus G) := by
  rw [graph,graph,listKey,listKey,← order G,List.map_map]
  simp only [Function.comp_def,same_site]
end

/-! Choose the accuracy parameter before the ambient type, vertex subset and input weights. Only the finite list of vertices is used by the underlying solver. -/

section
variable {V : Type} [LinearOrder V] (G : Graph V) [DecidableRel G.hard]

def solveOn (b : ℕ) (hb : 0 < b) : Option (V → ℕ) :=
  (Fund.solve (focus G) b hb).map (extend G)

theorem arbitrary_vertices (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, ∃ hb : 0 < b, ∀ (W : Type) [LinearOrder W] (H : Graph W)
      [DecidableRel H.hard], (∃ g, H.feasible g) →
      ∃ f g, solveOn H b hb = some f ∧ H.feasible f ∧ optimum H g ∧
        (worst H f : ℝ) ≤ 2^98 * (Graph.level H.verts.card : ℝ)^(3+ε) * (worst H g : ℝ) := by
  obtain ⟨b,hb,h⟩ := Fund.executable_approximation ε he
  refine ⟨b,hb,?_⟩
  intro W ord H rel feas
  obtain ⟨k,hk⟩ := feas
  obtain ⟨f,g,ans,ok,opt,le⟩ := h _ (focus H) ⟨restrict H k,(feasible H k).mpr hk⟩
  refine ⟨extend H f,extend H g,?_,extend_feasible H ok,extend_optimum H opt,?_⟩
  · rw [solveOn,ans]
    rfl
  · rw [extend_worst,extend_worst]
    rw [card] at le
    exact le
end

end Polylog.Exact.Induced
