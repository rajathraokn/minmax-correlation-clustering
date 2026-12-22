import Polylog.ForestMass
import Polylog.Baseline

namespace Polylog.Anchor.Table
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] (T : Table V) (F : Scene V)

theorem all_pairs_bound : (T.pairOrder F).length ≤ (Fintype.card V)^2 := by
  have nodup : (T.pairOrder F).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup nodup,pow_two,← Fintype.card_prod]
  exact (card_le_univ _).trans (Fintype.card_le_of_injective
    (fun q : T.PairId F => q.val) Subtype.val_injective)

end Polylog.Anchor.Table

namespace Polylog.Fund.Sheet
open Shared Work Anchor Finset
variable {V : Type} [LinearOrder V] {D : Sheet V} {A : Scale} {P : Plan V}
    {r : Request V} (h : D.Ready A r P) (j : ℕ)

def suppliers := ((base h j).pairOrder ((D.schedule A r).scene r j)).map (queryKey h j)

theorem supplier_injective (a : D.active A r j) :
    Function.Injective (queryKey h j) := by
  intro q q' eq
  have rank := congrArg (fun t : Route × ℕ × ℕ × ℕ => t.2.2.2) (Option.some.inj eq)
  exact Subtype.ext ((base h j).pair_eq (h.scene j a) (h.scene j a) q q' rfl rfl rank)

theorem suppliers_unique (a : D.active A r j) : (suppliers h j).Nodup :=
  List.Nodup.map (supplier_injective h j a) (List.nodup_dedup _)

theorem suppliers_count [Fintype V] (a : D.active A r j) :
    (suppliers h j).toFinset.card ≤ (Fintype.card V)^2 := by
  rw [List.toFinset_card_of_nodup (suppliers_unique h j a),suppliers,List.length_map]
  exact Table.all_pairs_bound _ _

theorem suppliers_deeper (k) (m : k ∈ (suppliers h j).toFinset) :
    Owner.depth (Route.owner A D.route) < Owner.depth k := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  exact Nat.lt_succ_of_le (Owner.owner_depth A D.route)

theorem suppliers_belong (k) (m : k ∈ (suppliers h j).toFinset) :
    Owner.belongs (D.report A r j) k := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  rfl

theorem splice_count {L : EventLog V} (loaded : Loaded h L) (a : D.active A r j) (Q : Net V) :
    let U := (suppliers h j).toFinset
    (splice h a Q).size = Q.size + ((∑ k ∈ U, (L.latest k).size) + U.card) := by
  let T := base h j
  let F := (D.schedule A r).scene r j
  let X := D.raw A r j
  have endNet (q : Pair h (j := j)) :
      X.nets T F X.N q = L.latest (queryKey h j q) := by
    unfold Samples.nets X
    rw [raw_end]
    exact loaded.2 j a q
  have packed : ((T.pairOrder F).map fun q => (X.nets T F X.N q).size + 1).sum =
      ((suppliers h j).map fun k => (L.latest k).size + 1).sum := by
    simp only [suppliers,List.map_map,Function.comp_def,endNet]
    rfl
  have total := List.sum_toFinset (fun k => (L.latest k).size + 1) (suppliers_unique h j a)
  rw [sum_add_distrib] at total
  dsimp only [splice,Table.repair]
  rw [Net.splice_size,packed,← total]
  simp

end Polylog.Fund.Sheet
