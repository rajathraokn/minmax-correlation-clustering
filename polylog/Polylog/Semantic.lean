import Polylog.CompareChildren

/-! Recover the level, epochs, pair and slot of each child from its
address. The two forms of descent have disjoint digit ranges. -/
namespace Polylog.Work.Digit

theorem coordinates {P q v w t : ℕ} (a : w < P) (b : t < P)
    (same : 1 + (q*P+w) = 1 + (v*P+t)) : q = v ∧ w = t := by
  have div (n k : ℕ) (lt : k < P) : (n*P+k)/P = n := by
    rw [add_comm,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt lt),Nat.div_eq_of_lt lt,zero_add]
  have e := Nat.add_left_cancel same
  have rank := congrArg (· / P) e
  rw [div _ _ a,div _ _ b] at rank
  subst v
  exact ⟨rfl,Nat.add_left_cancel e⟩

end Polylog.Work.Digit
namespace Polylog.Fund.Visit
open Shared Work Anchor Motion Sheet
variable {V : Type} [LinearOrder V] [Fintype V] (A : Scale) (P : Plan V)

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

theorem preserves : Preserves A P := by
  intro L i r s u v e t t' r' s' u' v' left right key
  cases left with
  | @old j a path yes ns =>
    cases right with
    | @old k d path' yes' ns' =>
      have digit : oldDigit u.ready a = oldDigit v.ready d := congrArg Route.head key
      have level : j = k := congrArg Digit.level digit
      subst k
      have h : Phase u v L i j :=
        ⟨⟨e,a,d,congrArg Digit.outer digit⟩,congrArg Digit.inner digit,path,path',yes,yes'⟩
      exact ⟨h.old_radius,h.old_history⟩
    | window d y paths good large =>
      have digit : oldDigit u.ready a = y.digit d := congrArg Route.head key
      have bad := congrArg Digit.branch digit
      simp [oldDigit,Window.digit,windowDigit,Digit.old,Digit.window] at bad
      exact (Nat.ne_of_gt (Nat.add_pos_left (Nat.zero_lt_succ 0) _) bad.symm).elim
  | @window j a x path yes ns =>
    cases right with
    | old d paths good large =>
      have digit : x.digit a = oldDigit v.ready d := congrArg Route.head key
      have bad := congrArg Digit.branch digit
      simp [oldDigit,Window.digit,windowDigit,Digit.old,Digit.window] at bad
    | @window k d y path' yes' ns' =>
      have digit : x.digit a = y.digit d := congrArg Route.head key
      have level : j = k := congrArg Digit.level digit
      subst k
      have h : Phase u v L i j :=
        ⟨⟨e,a,d,congrArg Digit.outer digit⟩,congrArg Digit.inner digit,path,path',yes,yes'⟩
      have branch := congrArg Digit.branch digit
      simp only [Window.digit,windowDigit,Digit.window] at branch
      obtain ⟨rank,slot⟩ := Digit.coordinates x.slot_lt y.slot_lt branch
      have pair := Table.pair_eq _ (u.ready.scene j a) (v.ready.scene j d)
        (x.pair a) (y.pair d) h.common h.scene rank
      exact ⟨h.window_radius x y,h.window_history x y pair slot⟩

end Polylog.Fund.Visit

/-! No cache hypothesis remains in the comparison with the attained
optimum. This reference solution uses classical selection of a track.
It gives no running time bound. -/
namespace Polylog.Fund
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V]

theorem stable_routes (G : Graph V) [DecidableRel G.hard] (b k : ℕ) :
    StableRoutes G b k :=
  stable_of_preserves (Visit.preserves _ _)

theorem lookup_complete (G : Graph V) [DecidableRel G.hard] (b k : ℕ)
    (sz : 0 < G.verts.card) (pos : 0 < b) : Lookup.Complete G b k (Lookup.pick G b k) :=
  (stable_routes G b k).complete sz pos

noncomputable def referenceSolve (G : Graph V) [DecidableRel G.hard] (b : ℕ) :=
  Store.solve G b (fun k => Lookup.atBudget G b k (Lookup.pick G b k))

theorem reference_approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (G : Graph V) [DecidableRel G.hard],
      (∃ g, G.feasible g) →
      ∃ f g, referenceSolve G b = some f ∧ G.feasible f ∧ optimum G g ∧
        (worst G f : ℝ) ≤ 2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * (worst G g : ℝ) := by
  obtain ⟨b,pos,ratio⟩ := StableRoutes.approximation (V := V) ε he
  exact ⟨b,pos,fun G _ => ratio G (fun _ k => stable_routes G b k)⟩

end Polylog.Fund
