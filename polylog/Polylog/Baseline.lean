import Polylog.Branching

/-! The LP at a given instant sees the fixed baseline and the current
domain and nets. The changing metric and exception flags are not LP
inputs. Forget them before comparing two calls. -/
namespace Polylog.Anchor.Scene
variable {V : Type} (F : Scene V)

def baseline : Scene V := { F with Y := F.Y₀, exc := ∅, d := F.d₀ }

end Polylog.Anchor.Scene

namespace Polylog.Fund.Samples
open Shared Work Anchor Motion
variable {V : Type} [LinearOrder V] [Fintype V] {F F' : Scene V}
    {G : Graph V} {B : ℚ} (S : Samples V) (T : Table V) (p : F.Valid G B) (i : ℕ)

structure Answer (V : Type) where
  x : Form.Vector V (V × V)
  clock : ℚ
  shared : Matrix V

def response : Answer V :=
  let U := S.run T p
  ⟨U.x i,U.stream.clock i,(T.form p).shared (U.x i)⟩

def spot : Samples V := ⟨0,S.grid,fun _ => S.Y i,fun _ => S.forest i⟩

attribute [local irreducible] Shared.LP.Model.run

theorem at_spot : S.response T p i = (S.spot i).response T p 0 := rfl

theorem baseline_response (q : F'.Valid G B) (eq : F.baseline = F'.baseline) :
    S.response T p i = S.response T q i := by
  cases F
  cases F'
  simp only [Scene.baseline,Scene.mk.injEq] at eq
  obtain ⟨rfl,_,rfl,_,rfl,_,rfl,rfl,rfl⟩ := eq
  rfl

theorem response_eq {S' : Samples V} {T' : Table V} (q : F'.Valid G B) (k : ℕ)
    (base : T = T') (scene : F.baseline = F'.baseline)
    (grid : S.grid = S'.grid) (dom : S.Y i = S'.Y k) (nets : S.forest i = S'.forest k) :
    S.response T p i = S'.response T' q k := by
  subst T'
  have eq : S.spot i = S'.spot k := by rw [spot,spot,grid,dom,nets]
  rw [at_spot,at_spot S' T q k,eq]
  exact baseline_response _ _ _ _ q scene

end Polylog.Fund.Samples

/-! Adapt the rank lookup argument in AstraDeviceFrondRoot.frond_index
to a baseline-dependent list of query pairs. The output forgets the
membership proof, so it can be compared across two visits. -/
namespace Polylog.Anchor.Table
open Shared
variable {V : Type} [DecidableEq V] (T : Table V) (F : Scene V)

def unrank (n : ℕ) : Option (V × V) :=
  ((T.pairOrder F)[n]?).map Subtype.val

variable {F} {G : Graph V} {B : ℚ} (p : F.Valid G B)
include p

theorem unrank_pair (q : T.PairId F) :
    T.unrank F.baseline ((T.pairOrder F).idxOf q) = some q.val := by
  have bound := List.idxOf_lt_length_iff.mpr (T.covers p q)
  change ((T.pairOrder F)[(T.pairOrder F).idxOf q]?).map Subtype.val = _
  rw [List.getElem?_eq_getElem bound,List.getElem_idxOf]
  rfl

theorem pair_eq {T' : Table V} {F' : Scene V} (p' : F'.Valid G B)
    (q : T.PairId F) (q' : T'.PairId F') (same : T = T') (scene : F.baseline = F'.baseline)
    (rank : (T.pairOrder F).idxOf q = (T'.pairOrder F').idxOf q') :
    q.val = q'.val := by
  have e := T.unrank_pair p q
  rw [rank,scene] at e
  subst T'
  exact Option.some.inj (e.symm.trans (T.unrank_pair p' q'))

end Polylog.Anchor.Table
