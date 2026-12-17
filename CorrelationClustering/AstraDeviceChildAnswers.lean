import CorrelationClustering.AstraDeviceChildZipRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def AnswerRows (xs : List (Fin n)) (s : Fitted n (Fin n)) :=
  s.val.rows.map (wireRow some) = wireAnswers (sourceValue s.val) xs

/-- Construction counters are absent from the wire encoding. -/
theorem child_tab {xs : List (Fin n)} (nd : xs.Nodup) (f : Fin n → Fin n × ℕ) :
    AnswerRows xs (fitTab nd f id).1 := by
  change (xs.map (fun x => (x,f x))).map (wireRow some) =
    xs.map (fun i => wordBits (some i) ++
      wordBits (some (fetch (i,0) i (xs.map (fun x => (x,f x)))).1))
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [fetch_map _ f xs i hi]
  rfl

#print axioms child_tab
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Positive depth always stores the full final tabulation, even on
the small packing branch. At depth zero the raw row list is empty. -/
theorem child_answers (B k d K Z : ℕ) (P : Finset (Fin n)) (read : Query (Fin n)) :
    AnswerRows (List.finRange n)
      (retainExecute (List.nodup_finRange n) B k (d+1) P K Z read).1 := by
  rw [retainExecute]
  unfold retainLayer retainFinal retainAttach
  exact child_tab (List.nodup_finRange n) _

#print axioms child_answers
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_blocks_append (tab : RetainTable n) (P : Finset (Fin n)) (s : Retained n)
    (z : Tape) :
    blocksFeed (childBlocks (tab ++ [(P,s)])) z =
      blockFeed (packedMask P,s.1.val.rows.map (wireRow some)) (blocksFeed (childBlocks tab) z) := by
  induction tab generalizing z with
  | nil => rfl
  | cons p tab ih =>
    unfold childBlocks at ih ⊢
    rw [List.cons_append,List.map_cons,List.map_cons,blocksFeed,blocksFeed]
    exact ih _

#print axioms child_blocks_append
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
