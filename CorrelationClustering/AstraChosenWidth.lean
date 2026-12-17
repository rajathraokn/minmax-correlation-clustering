import CorrelationClustering.AstraRatioBound
import CorrelationClustering.AstraNumeric

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {xs : List V}

def PathSafe (n r : ℕ) (u : Col V → ℚ) :=
  ∀ i s w, i+s = r → TableAt n r u i s w → SafeState n r s w

/-- Connect the actual winning trial with all reachable width bounds. -/
theorem chosen_width (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (G : SignedGraph V)
    (r B : ℕ) (w : Col V → ℚ)
    (hit : (measuredTrials xs G.pos G.neg r xs.length).1 = some (B,w)) :
    PathSafe xs.length r w := by
  let proc := denseRoutine xs r
  let test := accepted (asSolver proc) xs G.pos G.neg r
  rw [(measuredTrials_spec all nd _ _ r _ le_rfl).1,
    (trials_spec all nd proc _ _ _ le_rfl).1] at hit
  rcases LP.scan_spec test xs.length with ⟨eq,_⟩|⟨b,_,eq,pass,_⟩
  · rw [eq] at hit
    contradiction
  · rw [eq,Option.map_some] at hit
    have e := congrArg Prod.snd (Option.some.inj hit)
    dsimp only at e
    rw [← e]
    exact reachable_width all nd G (fun rs => unpack (proc rs)) b r pass

theorem tableBits_power (n r : ℕ) : tableBits n r ≤ (n+524288)^(7*r+18) := by
  apply le_trans _ (numbers_power n r)
  apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
  unfold mixBits
  omega

#print axioms chosen_width
#print axioms tableBits_power
end CorrelationClustering.Astra.Exec
