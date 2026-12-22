import Polylog.Jumps
import Polylog.Joint

namespace Polylog.Anchor.Table
open Motion Shared
variable {V : Type} [DecidableEq V] (A : Table V) (F : Scene V)

def events :=
  changes F.Y₀ (A.pairs F ×ˢ F.Y₀) A.path (Quota.threshold A.K) A.width A.N

def compact : Table V :=
  { A with N := (A.events F).card+1, path := A.path ∘ tick (A.events F) A.N }

theorem same_first : (A.compact F).metric 0 = A.metric 0 := by
  funext i u v
  simp [metric,compact,tick]

theorem same_last : (A.compact F).metric (A.compact F).N = A.metric A.N := by
  funext i u v
  simp [metric,compact,tick]

theorem same_shifted : (A.compact F).shifted F = A.shifted F :=
  compressed_marks F.Y₀ (A.pairs F ×ˢ F.Y₀) A.path (Quota.threshold A.K) A.width A.N

theorem same_exceptions : (A.compact F).exceptions F = A.exceptions F := by
  rw [exceptions,same_shifted]
  rfl

variable {A F} {G : Graph V} {B : ℚ} (p : A.Valid F G B)
include p

theorem Valid.compact : (A.compact F).Valid F G B := by
  refine ⟨p.old,p.moved,p.quota,p.width,p.mark,p.trial,?_,p.budget,?_,?_,?_,?_⟩
  · obtain ⟨L,η,c,h⟩ := p.epoch
    exact ⟨L,η,_,compress_segment _ _ _ _ _ h⟩
  · rw [same_last]
    exact p.test
  · rw [same_last]
    exact p.sep
  · rw [same_first]
    exact p.base
  · rw [same_last]
    exact p.link

theorem Valid.compact_length :
    (A.compact F).N + 1 ≤ Quota.threshold A.K / 100 + 2 := by
  obtain ⟨L,η,c,h⟩ := p.epoch
  have n : (A.events F).card ≤ (A.shifted F).card :=
    change_count _ _ _ _ _ _
  have few : 100*(A.shifted F).card ≤ Quota.threshold A.K := h.few
  change (A.events F).card+1+1 ≤ _
  omega

end Polylog.Anchor.Table
