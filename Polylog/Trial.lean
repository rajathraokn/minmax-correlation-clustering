import Polylog.CachePass
import Polylog.Total

/-! The budget driver now runs the traversal and constructs the
package. The hypotheses are about local page reads, retained forests
and the state update along one failed path. -/
namespace Polylog.Fund.Store
open Work Shared Polylog.Units
variable {V S E : Type} [LinearOrder V] [Fintype V] (C : Store V S E)
    (G : Graph V) [DecidableRel G.hard] (b k : ℕ)

def package :=
  let D := C.driver G b k
  ((D.engine (chooseScale G.verts.card b)).run).getD ⟨.empty,0,.leaf⟩

theorem package_valid (ok : C.Local G b k) (hn : 0 < G.verts.card) (hb : 0 < b) :
    (C.package G b k).Valid G b k := by
  obtain ⟨a,run,h⟩ := (ok.checked hn hb).checked.done
  unfold package
  dsimp only
  rw [run]
  exact h

theorem pass_bound (ok : C.Local G b k) (hn : 0 < G.verts.card) (hb : 0 < b) :
    ∃ n ≤ (16*G.verts.card^2)^(28*(2^b+150)+5), ∃ D,
      drive (C.driver G b k).step n (C.driver G b k).start = some D ∧ D.Valid G b k :=
  (ok.checked hn hb).terminates hn hb

def solve (stores : ℕ → Store V S E) :=
  if G.verts.card = 0 then some (fun _ : V => 0)
  else Budget.run (Package.test G b (fun j => (stores j).package G b j)) (hi G)

omit [DecidableRel G.hard] in
theorem approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (H : Graph V) [DecidableRel H.hard] (stores : ℕ → Store V S E),
      (0 < H.verts.card → ∀ j, (stores j).Local H b j) → (∃ g, H.feasible g) →
      ∃ f g, solve H b stores = some f ∧ H.feasible f ∧ optimum H g ∧
        (worst H f : ℝ) ≤ 2^98 * (Graph.level H.verts.card : ℝ)^(3+ε) * (worst H g : ℝ) := by
  obtain ⟨e,he',claim⟩ := Package.approximation (V := V) ε he
  refine ⟨e,he',?_⟩
  intro H _ stores localData feasible
  by_cases zero : H.verts.card = 0
  · have emp := Finset.card_eq_zero.mp zero
    refine ⟨fun _ => 0,fun _ => 0,?_⟩
    simp [solve,emp,Graph.feasible,optimum,worst,target]
  · have hn := Nat.pos_of_ne_zero zero
    unfold solve
    rw [ite_eq_right zero]
    exact claim H _ (fun j => (stores j).package_valid H e j (localData hn j) hn he') feasible

end Polylog.Fund.Store
