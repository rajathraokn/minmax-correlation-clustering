import Polylog.Load
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Ring.Rat

/-! Scale every incoming budget exactly. The denominator is a product,
so its bit length is bounded by the sum of input bit lengths. The upper
endpoint can be computed without constructing any feasible labeling. -/
namespace Polylog.Units
open Finset
variable {V : Type} (G : Graph V)

def den := ∏ a ∈ G.verts ×ˢ G.verts, (G.pos a.1 a.2).den * (G.neg a.1 a.2).den

def ticks (D : ℕ) (x : ℚ) := x.num.toNat * (D / x.den)

def value (g : V → ℕ) (u v : V) := if g u = g v then G.neg u v else G.pos u v

def row (g : V → ℕ) (u : V) := ∑ v ∈ G.verts, ticks (den G) (value G g u v)
def target (g : V → ℕ) := G.verts.sup (row G g)
def worst (g : V → ℕ) : ℚ := (target G g:ℚ)/den G
def hi := G.verts.sup fun u => ∑ v ∈ G.verts,
  (ticks (den G) (G.pos u v) + ticks (den G) (G.neg u v))

theorem pos : (0:ℚ) < den G := by
  have p : 0 < den G := prod_pos fun _ _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)
  exact_mod_cast p

theorem exact_ticks {x : ℚ} {D : ℕ} (nn : 0 ≤ x) (dv : x.den ∣ D) :
    (ticks D x:ℚ) = x*D := by
  have num : (x.num.toNat : ℚ) = (x.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr nn)
  have eq : (x.den:ℚ)*(↑(D/x.den : ℕ) : ℚ) = D := by exact_mod_cast Nat.mul_div_cancel' dv
  unfold ticks
  rw [Nat.cast_mul,num,← Rat.mul_den_eq_num,mul_assoc,eq]

theorem exact_row (g : V → ℕ) {u : V} (hu : u ∈ G.verts) :
    (row G g u:ℚ) = G.load g u * den G := by
  unfold row Graph.load
  rw [Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  have dv : (G.pos u v).den * (G.neg u v).den ∣ den G :=
    dvd_prod_of_mem (fun a : V × V => (G.pos a.1 a.2).den*(G.neg a.1 a.2).den)
      (mem_product.mpr ⟨hu,hv⟩ : (u,v) ∈ G.verts ×ˢ G.verts)
  unfold value
  split
  · exact exact_ticks (G.neg_nn _ _) (dvd_trans (dvd_mul_left _ _) dv)
  · exact exact_ticks (G.pos_nn _ _) (dvd_trans (dvd_mul_right _ _) dv)

theorem load_le (g : V → ℕ) (u : V) (hu : u ∈ G.verts) : G.load g u ≤ worst G g := by
  apply (le_div_iff₀ (pos G)).mpr
  rw [← exact_row G g hu]
  exact Nat.cast_le.mpr (le_sup (f := row G g) hu)

theorem attained (g : V → ℕ) (ne : G.verts.Nonempty) :
    ∃ u ∈ G.verts, worst G g = G.load g u := by
  obtain ⟨u,hu,eq⟩ := exists_mem_eq_sup G.verts ne (row G g)
  refine ⟨u,hu,(div_eq_iff (pos G).ne').mpr ?_⟩
  rw [target,eq,exact_row G g hu]

theorem upper (g : V → ℕ) : target G g ≤ hi G := by
  apply Finset.sup_le
  intro u hu
  refine le_trans ?_ (le_sup (s := G.verts) (f := fun z => ∑ v ∈ G.verts,
    (ticks (den G) (G.pos z v) + ticks (den G) (G.neg z v))) hu)
  apply sum_le_sum
  intro v _
  unfold value
  split
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _

theorem start (g : V → ℕ) (u : V) (hu : u ∈ G.verts) :
    G.load g u ≤ (hi G:ℚ)/den G :=
  (load_le G g u hu).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (upper G g)) (pos G).le)

end Polylog.Units
