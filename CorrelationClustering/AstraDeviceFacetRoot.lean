import CorrelationClustering.AstraDeviceRelayRoot
import CorrelationClustering.AstraBoxFrontRest

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History UnitBox

def facetGrid (n : ℕ) :=
  let es := (List.range n).product (List.range n)
  es.product es

theorem facet_grid (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → List SparseRow) :
    (facetGrid n).flatMap (fun p => f p.1.1 p.1.2 p.2.1 p.2.2) = frontQuad n f := by
  simp only [facetGrid,List.product,List.flatMap_assoc,List.flatMap_map,Function.comp_def,frontQuad]

theorem facet_count (n k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → List SparseRow)
    (h : ∀ a b x y, (f a b x y).length = k) :
    (frontQuad n f).length = n^4 * k := by
  rw [← facet_grid]
  have aux (ps : List ((ℕ × ℕ) × (ℕ × ℕ))) :
      (ps.flatMap (fun p => f p.1.1 p.1.2 p.2.1 p.2.2)).length = ps.length * k := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [aux]
  have mul {α β : Type} (xs : List α) (ys : List β) :
      (xs.product ys).length = xs.length * ys.length := List.length_product _ _
  simp only [facetGrid,mul,List.length_range]
  ring

theorem facet_geometry (n j : ℕ) :
    (frontQuad n (frontGeometry n j)).length = n^4 * (5+n) := by
  apply facet_count
  intros
  simp [frontGeometry]
  omega

theorem facet_advance (n j B : ℕ) (child : ℕ → ℕ → ℕ) (adj : ℕ → List ℕ) :
    (frontQuad n fun a b x y => frontAdvance n j (child a b) B a b x y (adj x)).length =
      n^4 * 3 := by
  apply facet_count
  intros
  simp [frontAdvance]

theorem facet_layer (as : List FrontRow) (n r B j prev depth : ℕ) :
    (frontLayer as n r B j prev depth).length =
      n^4 * (5+n) + if depth < r then n^4 * 3 else 0 := by
  rw [frontLayer,List.length_append,facet_geometry]
  split
  · rw [facet_advance]
  · rfl

end CorrelationClustering.Astra.Exec.Bits.Radial.Device
