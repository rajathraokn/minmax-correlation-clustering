import CorrelationClustering.AstraDevicePair
import CorrelationClustering.AstraDeviceEval

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

theorem same_labels (x y : Option (Fin n)) (t : Tape) :
    Stops sameWord (true,(wordBits x).reverse,(wordBits y).reverse ++ t,[],[])
      ((labelTest x y).1,[],t,[],[]) (labelWidth n) := by
  have len (z : Option (Fin n)) : (wordBits z).reverse.length = labelWidth n := by
    rw [List.length_reverse]
    exact field_length _ _
  have g := same_stops true (wordBits x).reverse (wordBits y).reverse t
    ((len y).trans (len x).symm)
  have e : (wordBits x).reverse = (wordBits y).reverse ↔ x = y := by
    refine ⟨fun h => ?_,by rintro rfl; rfl⟩
    have eq := congrArg List.reverse h
    simp only [List.reverse_reverse] at eq
    have z := (field_prefix (labelWidth n) _ _ (code_lt x) (code_lt y)
      [] [] (by simpa [wordBits] using eq)).1
    simpa [decode_code] using congrArg (labelDecode n) z
  have b : (true && decide ((wordBits x).reverse = (wordBits y).reverse)) = (labelTest x y).1 := by
    rw [Bool.eq_iff_iff,Bool.true_and,decide_eq_true_eq,e,(labelTest_spec x y).1]
  rw [b,len] at g
  exact g

#print axioms same_labels
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ} {A : Type}

def firstHalf := seqTable readRow preparePair (fun _ => false)
def secondHalf := seqTable readRow sameWord (fun _ => true)
def pairTest := seqTable firstHalf secondHalf (fun _ => Sum.inl ReadPhase.find)

abbrev PairPC := Sum (Sum ReadPhase Bool) (Sum ReadPhase Bool)
def pairStart (x c : Fin n) (t : Tape) : Config PairPC :=
  (.inl (.inl .find),wordBits (some c),t,[],(wordBits (some x)).reverse)
def pairEnd (b : Bool) (t : Tape) : Config PairPC := (.inr (.inr b),[],t,[],[])

/-- Both labels are fetched by the finite program. The only caller data
are two vertex codes, the framed rows, a common default and a suffix. -/
theorem pair_stops (code : A → Option (Fin n)) (a : A) (x c : Fin n)
    (rows : List (Fin n × A × ℕ)) (s : Tape) :
    let t := rowInput code a rows s
    let lab := fun i => code (fetch (a,0) i rows).1
    ∃ k ≤ 2*((rows.length+1)*(4*labelWidth n+4))+5*labelWidth n+6,
      Stops pairTest (pairStart x c t) (pairEnd (labelTest (lab x) (lab c)).1 t) k := by
  intro t lab
  have len (z : Option (Fin n)) : (wordBits z).length = labelWidth n := field_length _ _
  obtain ⟨i,b,h⟩ := read_rows code a c rows s (wordBits (some x)).reverse
  rw [List.reverse_reverse] at h
  have f := seq_stops (fun _ => false) h (prepare_stops (wordBits (lab c))
    (wordBits (some x)) t ((len _).trans (len _).symm))
  obtain ⟨j,d,g⟩ := read_rows code a x rows s (wordBits (lab c))
  have r := seq_stops (fun _ => true) g (same_labels (lab x) (lab c) t)
  have z := seq_stops (fun _ => Sum.inl ReadPhase.find) f r
  refine ⟨_,?_,z⟩
  simp only [List.length_reverse,len] at b d ⊢
  omega

#print axioms pair_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

/-- One membership decision for an enumerated candidate in the actual
source-backed class scan. The source rows must already be on the tape. -/
theorem class_execution {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j L : ℕ)
    (U : Finset (Fin n)) (x c : Fin n) (hx : x ∈ U) (s : Tape) :
    let src := (sourceLabels xs get cs j L).1.val
    let t := rowInput id none src.rows s
    let hits := (classScan xs U (wireLabel src id) c).1
    runFor pairTest (12*(n+2)^2) (pairStart x c t) =
      some (pairEnd (decide (x ∈ hits)) t) := by
  intro src t hits
  have len : src.rows.length ≤ n := (sourceLabels xs get cs j L).1.property.le.trans (retainSize nd)
  have read (z : Fin n) := wireLabel_spec src id len z
  have eq := (classScan_spec all nd U _ (sourceValue src) _ read c).1
  have b : decide (x ∈ hits) = (labelTest (sourceValue src x) (sourceValue src c)).1 := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,(labelTest_spec _ _).1]
    unfold hits
    rw [eq,Finset.mem_filter]
    simp [hx]
  rw [b,runFor_iff]
  obtain ⟨k,bound,h⟩ := pair_stops id (none : Option (Fin n)) x c src.rows s
  refine ⟨k,bound.trans ?_,h⟩
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  calc
    _ ≤ 2*((n+1)*(4*(n+1)+4))+5*(n+1)+6 := by gcongr
    _ ≤ 12*(n+2)^2 := by nlinarith

#print axioms class_execution
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
