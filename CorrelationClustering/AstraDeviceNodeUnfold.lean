import CorrelationClustering.AstraDeviceDepthBundle

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def frontCost (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :=
  let j := chosenTick get S m u k
  unfoldWork (scoreJobs get S m u k)+1+(judgeWork (gridPairs get S m u k)+1+
    (trialWork n S.card (gridTrials get S m u k)+1+
    (emitTime S.card j+1+(stampCost n S.card j+1))))

theorem node_charge (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n)) (m k Z : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let u := (scaleWord k Z).1.1
    frontCost get S m u k ≤ passBudget n + 78*radixSize read m k Z ^ 6 := by
  intro get u
  let R := radixSize read m k Z ^ 6
  have a : limitWork (gridQueries get S m u k)+2 ≤ R := limit_charge read S m k Z
  have b := stamp_rate hn get S m u k
  have c := emit_cap hn get S m u k
  have d : trialWork n S.card (gridTrials get S m u k)+1 ≤ passBudget n+R :=
    trial_charge hn read S m u k Z
  have e : judgeWork (gridPairs get S m u k)+1 ≤ R := judge_charge read S m u k Z
  have f : unfoldWork (scoreJobs get S m u k)+1 ≤ 8*R := (unfold_charge read S m u k Z).2
  dsimp only [frontCost]
  omega

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem node_prefix (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k Z : ℕ)
    (t z v : Tape) (a : Four Tape) (i : ℕ) :
    let cs := gridCenters get S m u k
    let qs := gridQueries get S m u k
    let row := qs.map Prod.fst
    (∃ r, Stops depthReply (.inl .next,replyInput cs qs Z t z v) (r,a) i) →
    ∃ r, Stops depthUnfold (.inl .next,unfoldInput cs row (scoreJobs get S m u k) Z t z v)
      (r,a) (frontCost get S m u k+i) := by
  intro cs qs row h
  obtain ⟨r,h⟩ := h
  have u₁ := seq_stops (q := depthReply) (fun _ => .inl .next)
    (stamp_input get S m u k Z row t z v) h
  have em := emit_input cs row (chosenTick get S m u k) Z t z v
  have len : cs.length = S.card := (grid_centers get S m u k).1
  rw [len] at em
  have u₂ := seq_stops (q := depthStamp) (fun _ => .inl (.inl (.inl (.inl (.inl .start))))) em u₁
  have u₃ := seq_stops (q := depthEmit) (fun _ => .inl (.inl (false,false)))
    (trial_input get S m u k Z row t z v) u₂
  have u₄ := seq_stops (q := depthTrial) (fun _ => .inl (.inl (.inl (.inl (.inl .first)))))
    (judge_input get S m u k Z row t z v) u₃
  have u₅ := seq_stops (q := depthJudge) (fun _ => .inl .start)
    (unfold_input get S m u k Z row t z v) u₄
  simp only [frontCost,Nat.add_assoc] at u₅ ⊢
  exact ⟨_,u₅⟩

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem node_unfold (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (k K Z B D : ℕ) (hk : K ≤ n+Z) (t v : Tape) (y : List (Fin n)) :
    let get := (meterMatrix (List.finRange n) read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let cs := gridCenters get S m u k
    let qs := gridQueries get S m u k
    let E := (Mix.execute (List.finRange n) B k 2 S K Z read).2
    let a := sealTapes ([],[],[],writtenIds y []) []
    (∃ i ≤ 133651*D + passBudget n + 11*E,
      ∃ r, Stops depthReply (.inl .next,replyInput cs qs Z t [] v) (r,a) i) →
    ∃ j ≤ 133651*D + 2*passBudget n + 89*E,
      ∃ r, Stops depthUnfold
        (.inl .next,unfoldInput cs (qs.map Prod.fst) (scoreJobs get S m u k) Z t [] v)
        (r,a) j := by
  intro get m u cs qs E a h
  obtain ⟨i,hi,h⟩ := h
  have root := radix_charge read B k K Z 1 S
  rw [indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B k 2 S K Z read (by simpa using hk)] at root
  have c : frontCost get S m u k ≤ passBudget n+78*E :=
    (node_charge hn read S m k Z).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 78 root) _)
  exact ⟨_,by show frontCost get S m u k+i ≤ _; omega,node_prefix get S m u k Z t [] v a i h⟩

#print axioms node_charge
#print axioms node_prefix
#print axioms node_unfold
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
