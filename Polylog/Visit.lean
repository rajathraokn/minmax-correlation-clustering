import Polylog.Seal

/-! A visit needs one supplier forest and the recorded net changes.
The LP history, both epoch boundaries, the journal notice, and the
new forest at a failed level are computed. -/
namespace Polylog.Fund
open Work Shared Sheet Finset
variable {V : Type} [LinearOrder V]

structure Visit (A : Scale) (P : Plan V) (r : Request V) where
  data : Sheet V
  ready : data.Ready A r P
  domain : Finset V
  tree : Net V

namespace Visit
variable {A : Scale} {P : Plan V} {r : Request V} (u : Visit A P r)

structure Valid (J : Journal) : Prop where
  paths : Paths u.ready
  grow : r.Y ⊆ u.domain
  legal : Net.Legal P.G P.B u.domain u.tree
  current : u.tree.model P.G P.B u.domain 1 r.d
  prior : ∀ j, u.data.active A r j → u.data.protectedAt A r P j J u.domain u.tree

def note (j : ℕ) := u.data.notice r j

def patch (j : ℕ) :=
  if a : u.data.active A r j then splice u.ready a u.tree else u.tree

structure Repaired (J : Journal) (j : ℕ) : Prop where
  step : Net.Step P.G P.B u.domain u.tree u.domain (u.patch j)
  history : u.data.protectedAt A r P j ((u.note j).write A J) u.domain (u.patch j)

variable [Fintype V]

def blocked (j : ℕ) := ∃ a : u.data.active A r j,
  (u.data.raw A r j).answer (base u.ready j) (u.ready.scene j a) = none

variable {u} {J : Journal} (v : u.Valid J)
include v

theorem Valid.repair {j : ℕ} (fail : u.blocked j) :
    (u.note j).Valid A J ∧ u.Repaired J j := by
  obtain ⟨a,no⟩ := fail
  obtain ⟨note,step,hist⟩ :=
    u.ready.commit a u.tree v.paths v.grow v.legal v.current (v.prior j a) no
  refine ⟨note,⟨?_,?_⟩⟩
  · rw [patch,dite_eq_left a]
    exact step
  · rw [patch,dite_eq_left a]
    exact hist

end Visit
end Polylog.Fund
