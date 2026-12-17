import CorrelationClustering.AstraIndexedLayer

/- Claude Code, proposal h. The counts model control events separately from probes. -/

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- Instrumented enumerate xs U = xs.filter (· ∈ U): one frame per cell of xs, and a
membership test that walks the representative of U, at most U.card cells plus the end. -/
def enumTrace (U : Finset V) : List V → List V × ℕ
  | [] => ([],1)
  | x :: rest =>
    let t := enumTrace U rest
    (if x ∈ U then x :: t.1 else t.1,t.2 + (U.card+1) + 1)

theorem enumTrace_spec (U : Finset V) (xs : List V) :
    (enumTrace U xs).1 = enumerate xs U ∧ (enumTrace U xs).2 = xs.length*(U.card+2)+1 := by
  induction xs with
  | nil => simp [enumTrace,enumerate]
  | cons x rest ih =>
    obtain ⟨e,c⟩ := ih
    constructor
    · simp only [enumTrace,enumerate,List.filter_cons,decide_eq_true_eq] at e ⊢
      split_ifs <;> simp [e]
    · simp only [enumTrace,List.length_cons,c]
      ring

#print axioms enumTrace_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

theorem map_sum_le {α : Type*} (l : List α) (g : α → ℕ) (C : ℕ) (h : ∀ x, g x ≤ C) :
    (l.map g).sum ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h x
    omega

#print axioms map_sum_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- The keys meterSelect keeps: rows of the enumerated list whose flag is set, projected. -/
def selectKeys (xs : List V) (U : Finset V) (f : V → Bool × ℕ) : List V :=
  (((enumerate xs U).map (fun x => (x,f x))).filter (fun r => r.2.1)).map Prod.fst

/-- Instrumented meterSelect. It enumerates with enumTrace, builds the rows (calling f, whose
own control is fc), filters them, projects the keys, deduplicates them as List.dedup does
(distinctCount charges the deduplicated suffix), and maps and sums the charges. Each list pass counts
one frame per cell plus the end. -/
def selectTrace (xs : List V) (U : Finset V) (f : V → Bool × ℕ) (fc : V → ℕ) :
    (Finset V × ℕ) × ℕ :=
  let e := enumTrace U xs
  let rows := e.1.map (fun x => (x,f x))
  let kept := rows.filter (fun r => r.2.1)
  let keys := kept.map Prod.fst
  let dd := distinctCount keys
  ((keys.toFinset,(rows.map (fun r => r.2.2)).sum),
    e.2 + (rows.length+1) + (e.1.map fc).sum + (rows.length+1) + (kept.length+1) +
      (keys.length+1+dd.2) + 2*(rows.length+1))

theorem selectTrace_fst (xs : List V) (U : Finset V) (f : V → Bool × ℕ) (fc : V → ℕ) :
    (selectTrace xs U f fc).1 = meterSelect xs U f := by
  simp only [selectTrace,meterSelect,(enumTrace_spec U xs).1]

#print axioms selectTrace_fst
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- The instrumented deduplication returns exactly the representative of meterSelect's set,
so the card work is a walk of that list. -/
theorem selectTrace_dedup (xs : List V) (U : Finset V) (f : V → Bool × ℕ) :
    (meterSelect xs U f).1.val = ((distinctCount (selectKeys xs U f)).1 : Multiset V) ∧
    (meterSelect xs U f).1.card = (distinctCount (selectKeys xs U f)).1.length := by
  have k : (meterSelect xs U f).1 = (selectKeys xs U f).toFinset := rfl
  rw [k,(distinct_spec (selectKeys xs U f)).1]
  exact ⟨List.toFinset_val _,List.card_toFinset _⟩

#print axioms selectTrace_dedup
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

def selectCap (N u : ℕ) := N*(u+2) + N^2 + 6*(N+1) + 1

/-- Control of selectTrace for any list xs and set U (no Nodup, no coverage assumed):
the fixed list work plus the control of the calls to f. -/
theorem selectTrace_le (xs : List V) (U : Finset V) (f : V → Bool × ℕ) (fc : V → ℕ) :
    (selectTrace xs U f fc).2 ≤ selectCap xs.length U.card + ((enumerate xs U).map fc).sum := by
  obtain ⟨e,c⟩ := enumTrace_spec U xs
  have dd := (distinct_spec (selectKeys xs U f)).2
  have hl : (enumerate xs U).length ≤ xs.length := List.length_filter_le _ _
  have hk : (((enumerate xs U).map (fun x => (x,f x))).filter (fun r => r.2.1)).length ≤
      xs.length := (List.length_filter_le _ _).trans (by rw [List.length_map]; exact hl)
  have sq := Nat.pow_le_pow_left hk 2
  simp only [selectKeys,List.length_map] at dd
  unfold selectTrace selectCap
  simp only [e,c,List.length_map]
  omega

#print axioms selectTrace_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

theorem meterSelect_card (xs : List V) (U : Finset V) (f : V → Bool × ℕ) :
    (meterSelect xs U f).1.card ≤ (enumerate xs U).length ∧ (enumerate xs U).length ≤ xs.length := by
  refine ⟨?_,List.length_filter_le _ _⟩
  have k : (meterSelect xs U f).1 = (selectKeys xs U f).toFinset := rfl
  rw [k]
  refine (List.toFinset_card_le _).trans ?_
  simp only [selectKeys,List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_map _).le

#print axioms meterSelect_card
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- Instrumented indexedLight. For each row x it runs the instrumented inner select over U
(probing get at (y,x), so reads need not be symmetric), walks the inner set's representative
to take its card, compares with M, and then runs the instrumented outer select. -/
def lightTrace (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n))
    (L M : ℕ) : (Finset (Fin n) × ℕ) × ℕ :=
  let inner := fun x => selectTrace xs U (fun y => probeAt get 1 L y x) (fun _ => 0)
  selectTrace xs U (fun x => (decide ((inner x).1.1.card ≤ M),(inner x).1.2))
    (fun x => (inner x).2 + ((inner x).1.1.card + 1) + 1)

/-- The instrumented pass returns exactly indexedLight's set and probe charges. -/
theorem lightTrace_fst (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n))
    (L M : ℕ) : (lightTrace xs get U L M).1 = indexedLight xs get U L M := by
  simp only [lightTrace,indexedLight,selectTrace_fst]

#print axioms lightTrace_fst
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

def lightCap (N u : ℕ) := selectCap N u + N*(selectCap N u + N + 2)

/-- Extra control of the light pass for every list xs, set U (empty included) and read table. -/
theorem lightTrace_le (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n))
    (L M : ℕ) : (lightTrace xs get U L M).2 ≤ lightCap xs.length U.card := by
  have row : ∀ x, (selectTrace xs U (fun y => probeAt get 1 L y x) (fun _ => 0)).2 +
      ((selectTrace xs U (fun y => probeAt get 1 L y x) (fun _ => 0)).1.1.card + 1) + 1 ≤
      selectCap xs.length U.card + xs.length + 2 := by
    intro x
    have a := selectTrace_le xs U (fun y => probeAt get 1 L y x) (fun _ => 0)
    simp only [List.map_const',List.sum_replicate,smul_eq_mul,mul_zero,add_zero] at a
    have b := meterSelect_card xs U (fun y => probeAt get 1 L y x)
    rw [selectTrace_fst]
    omega
  have outer := selectTrace_le xs U
    (fun x => (decide ((selectTrace xs U (fun y => probeAt get 1 L y x) (fun _ => 0)).1.1.card ≤ M),
      (selectTrace xs U (fun y => probeAt get 1 L y x) (fun _ => 0)).1.2))
    (fun x => (selectTrace xs U (fun y => probeAt get 1 L y x) (fun _ => 0)).2 +
      ((selectTrace xs U (fun y => probeAt get 1 L y x) (fun _ => 0)).1.1.card + 1) + 1)
  have s := map_sum_le (enumerate xs U) _ _ row
  have hl : (enumerate xs U).length ≤ xs.length := List.length_filter_le _ _
  have t := Nat.mul_le_mul_right (selectCap xs.length U.card + xs.length + 2) hl
  unfold lightTrace lightCap
  dsimp only
  omega

#print axioms lightTrace_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

theorem lightCap_le (N u : ℕ) : lightCap N u ≤ 12*(N+u+2)^3 := by
  unfold lightCap selectCap
  ring_nf
  omega

#print axioms lightCap_le
end CorrelationClustering.Astra.Exec.Bits.Radial
