import Polylog.Recent
import Polylog.Tuned

/-! Select the last joint epoch using the objective clock computed
from the actual systems. Even on a failing trial, the suffix has the
same last forest and the same decision. -/
namespace Polylog.Fund.Samples
open Anchor Shared Shared.LP Work Motion Finset
variable {V : Type} (S : Samples V)

def afterAt (a : ℕ) : Samples V :=
  ⟨S.N-a,S.grid,fun i => S.Y (a+i),fun i => S.forest (a+i)⟩

variable [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V} {B : ℚ}
    (T : Table V) (p : F.Valid G B) (L : ℕ)

def labels := tag (S.run T p).stream.clock S.Y (Quota.threshold T.K) T.width L
def offset := recent (S.labels T p L) S.N
def trim := S.afterAt (S.offset T p L)

theorem offset_le : S.offset T p L ≤ S.N := (recent_spec _ _).1

theorem final_time : S.offset T p L + (S.trim T p L).N = S.N :=
  Nat.add_sub_of_le (S.offset_le T p L)

theorem last_set : (S.trim T p L).Y (S.trim T p L).N = S.Y S.N :=
  congrArg S.Y (S.final_time T p L)

theorem last_forest : (S.trim T p L).forest (S.trim T p L).N = S.forest S.N :=
  congrArg S.forest (S.final_time T p L)

attribute [local irreducible] Model.run

theorem last_answer : (S.trim T p L).answer T p = S.answer T p :=
  congrArg (fun i => T.attempt p (S.Y i) (S.nets T F i) S.grid) (S.final_time T p L)

theorem trim_same :
    let U := S.trim T p L
    U.labels T p L 0 = U.labels T p L U.N := by
  change S.labels T p L (S.offset T p L + 0) =
    S.labels T p L (S.offset T p L + (S.trim T p L).N)
  rw [S.final_time]
  exact (recent_spec (S.labels T p L) S.N).2

omit [Fintype V] in
theorem after_path (h : Family (T.form p) S.Y (S.nets T F) S.N)
    {a : ℕ} (le : a ≤ S.N) :
    let U := S.afterAt a
    Family (T.form p) U.Y (U.nets T F) U.N := by
  refine ⟨?_,fun k => ⟨(h.path k).legal (show a+0 ≤ S.N from le),?_⟩⟩
  · intro i hi
    change i < S.N-a at hi
    exact h.grows (a+i) (by omega)
  · intro i hi
    change i < S.N-a at hi
    exact (h.path k).next (a+i) (by omega)

omit [Fintype V] in
include p in
theorem pair_count (last : F.Y = S.Y S.N) :
    (T.pairs F).card ≤ (S.Y S.N).card*(S.Y S.N).card := by
  have sub : F.anchors ⊆ S.Y S.N := by
    rw [← last]
    exact fun _ h => p.grows (p.info h).1
  apply (card_le_card (show T.pairs F ⊆ F.anchors ×ˢ F.anchors from filter_subset ..)).trans
  rw [card_product]
  exact Nat.mul_le_mul (card_le_card sub) (card_le_card sub)

variable {S T p} {A : Scale}

theorem trim_sound (ok : A.Valid) (wide : 1 ≤ T.width*A.Z)
    (path : Family (T.form p) S.Y (S.nets T F) S.N)
    (grid : S.grid = A.meshSize) (first : F.Y₀ ⊆ S.Y 0) (last : F.Y = S.Y S.N)
    (cap : F.Y.card ≤ 2^A.L) : (S.trim T p A.L).Sound T p A.L := by
  let U := S.trim T p A.L
  have live : Family (T.form p) U.Y (U.nets T F) U.N :=
    S.after_path T p path (S.offset_le T p A.L)
  have tailEq : F.Y = U.Y U.N := last.trans (S.last_set T p A.L).symm
  have bound : (U.Y U.N).card ≤ 2^A.L := tailEq ▸ cap
  have count := Scale.bound_joint (A := A) bound (U.pair_count T p tailEq)
  refine ⟨lt_of_lt_of_eq ok.mesh_pos grid.symm,live,first.trans (path.inclusion (Nat.zero_le _)
    (S.offset_le T p A.L)),tailEq,?_⟩
  intro _
  have dim : (U.run T p).stream.d ≤ A.bound := count
  have eq : (U.run T p).stream.error =
      4*(((U.run T p).stream.d:ℚ)*Grid.mesh A.meshSize) := by
    unfold Stream.error
    rw [show (U.run T p).stream.m = A.meshSize from grid]
  exact tuned_period ok (Quota.parameters T.K).1 T.pos wide dim eq
    (fun _ _ h e => live.inclusion h e) bound (S.trim_same T p A.L)

end Polylog.Fund.Samples
