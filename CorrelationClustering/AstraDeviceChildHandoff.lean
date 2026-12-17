import CorrelationClustering.AstraDeviceChildAnswers

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def childTail (P : Finset (Fin n)) (tab : RetainTable n) (z : Tape) :=
  protect (packedMask P).reverse (blocksFeed (childBlocks tab) z)

theorem child_handoff (P : Finset (Fin n)) (tab : RetainTable n) (s : Retained n)
    (z : Tape) (hn : 0 < n) (rows : AnswerRows (List.finRange n) s.1) :
    let ids := (List.finRange n).map (sourceValue s.1.val)
    Stops childWire (.inl (.inl .count),[],childTail P tab z,[],writtenIds ids [])
      (.inr .done,[],blocksFeed (childBlocks (tab ++ [(P,s)])) z,[],[]) (childWireTime n) := by
  intro ids
  rw [child_blocks_append,blockFeed,show s.1.val.rows.map (wireRow some) = _ from rows]
  exact child_wire (sourceValue s.1.val) (childTail P tab z) hn

#print axioms child_handoff
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_wire_budget (n : ℕ) (hn : 0 < n) :
    1+childWireTime n ≤ passBudget n := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n :=
    Nat.le_mul_of_pos_left _ hn
  nlinarith [child_wire_time n,Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms child_wire_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_wire_batch (ps : List (Finset (Fin n))) (len : ps.length ≤ n) :
    (ps.map (fun _ => 1+childWireTime n)).sum ≤ passBudget n := by
  have h := Words.sum_le_length ps (fun _ => 1+childWireTime n) (2*(63*(n+2)^3))
    (fun _ _ => by nlinarith [child_wire_time n,Nat.zero_le (n^3),Nat.zero_le (n^2)])
  exact h.trans (Nat.mul_le_mul_right _ len)

#print axioms child_wire_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
