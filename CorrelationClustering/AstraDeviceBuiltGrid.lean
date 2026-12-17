import CorrelationClustering.AstraDeviceRecordCost

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)

theorem record_space (read : Query (Fin n)) (Z : ℕ) (z : Tape) :
    (unary n).length+(scaleTape Z).length+(wordBits (n := n) none).length+
      (protect (recordStream ps U tab z).reverse (matrixInput read)).length ≤
        recordTime ps U tab z + stageTime read Z := by
  rw [protect_length,List.length_reverse,show (unary n).length = n by simp [unary],
    show (wordBits (n := n) none).length = labelWidth n from field_length _ _]
  unfold recordTime tailsTime stageTime
  omega

#print axioms record_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def builtGrid := seqTable buildRecords stagedGrid
  (fun _ => Sum.inl (Sum.inl (Sum.inl (Sum.inl SavePC.start))))

def BuiltBound (read : Query (Fin n)) (Z u : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (tab : RetainTable n) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (k : ℕ) :=
  let cs := List.finRange n
  let get := (meterMatrix cs read).1
  let H := (heavyScan cs U f b).1
  let Q := (indexedPack cs get u (enumerate cs H)).1.1
  ∀ z : Tape,
    let T := stageTime read Z+1+(matrixTime get u+1)+6177627*k+2*z.length
    ∃ i ≤ T,
      Stops builtGrid (.inl (.inl (.inl (.inl .start))),unary n,scaleTape Z,wordBits (n := n) none,
        protect (recordStream ps U tab z).reverse (matrixInput read))
        (.inr (.inr (.inr (.inr (.inr (.done (decide (1 < Q.card))))))),
          (packedMask Q).reverse,gridTape f,
          protect (packedMask H) (splitFlags U f b ++ heavyWidth n (savedTapes read Z z)),[]) i ∧
      ∀ j d, drive builtGrid j (.inl (.inl (.inl (.inl .start))),unary n,scaleTape Z,wordBits (n := n) none,
        protect (recordStream ps U tab z).reverse (matrixInput read)) = some d →
        j ≤ i ∧ tapeSize d ≤ 5*T

theorem built_pack (read : Query (Fin n)) (Z u : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (tab : RetainTable n) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (k : ℕ) (hn : 0 < n) (fb : identityDefaults tab)
    (len : (sourceRecords ps U tab).length ≤ k) (lb : passBudget n ≤ k)
    (h : StagedBound read Z u (sourceRecords ps U tab) U f b k) :
    BuiltBound read Z u ps U tab f b k := by
  obtain ⟨i,hi,run⟩ := h
  intro z T
  have r := seq_stops (q := stagedGrid)
    (fun _ => Sum.inl (Sum.inl (Sum.inl (Sum.inl SavePC.start))))
    (record_build ps U tab hn fb (scaleTape Z) z (matrixInput read)) (run z).1
  have c := record_charge ps U tab hn fb z
  have bound : recordTime ps U tab z+1+i ≤ T := by unfold T; omega
  refine ⟨_,bound,r,fun j d e => ?_⟩
  obtain ⟨le,size⟩ := stops_space r e
  have a := (Nat.add_le_add_right (record_space ps U tab read Z z)
    (4*(recordTime ps U tab z+1+i)))
  have cap := size.trans a
  exact ⟨le,by unfold T at *; omega⟩

#print axioms built_pack
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
