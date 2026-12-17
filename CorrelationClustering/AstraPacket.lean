import CorrelationClustering.AstraNumeric

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {vs : List V} {r : ℕ}

abbrev Digit (b : ℕ) := Fin (2^b+1)

/-- The only output required from the LP routine is a fixed list of bounded
integers with a common denominator. The caller supplies the column order. -/
abbrev Packet (xs : List V) (r : ℕ) :=
  Digit (bitBound xs.length r) ×
    {l : List (Digit (bitBound xs.length r)) // l.length = (columns xs r).length}

def getNum (p : Packet vs r) (c : Col V) :=
  lookupCount 0 c ((columns vs r).zip (p.2.val.map Fin.val))

def unpack (p : Packet vs r) : Proposal V :=
  (p.1.val,fun c => (getNum p c).1)

theorem packet_size (p : Packet vs r) (c : Col V) :
    p.2.val.length ≤ (vs.length^2+1)^r * vs.length^4 ∧
    (getNum p c).2 ≤ p.2.val.length := by
  refine ⟨p.2.property.le.trans (columns_bound vs r),?_⟩
  apply (lookupCount_spec _ _ _).2.trans
  simp [p.2.property]

private theorem read_map (xs : List (Col V)) (f : Col V → Digit b)
    (c : Col V) (h : c ∈ xs) :
    (lookupCount 0 c (xs.zip ((xs.map f).map Fin.val))).1 = (f c).val := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x = c
    · simp [e,lookupCount]
    · simpa [lookupCount,e] using ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

def encode (xs : List V) (r : ℕ) (u : Proposal V) : Packet xs r :=
  let clip (a : ℕ) : Digit (bitBound xs.length r) :=
    ⟨min (2^(bitBound xs.length r)) a,Nat.lt_succ_of_le (min_le_left _ _)⟩
  (clip (max 1 u.1),⟨(columns xs r).map (fun c => clip (u.2 c)),List.length_map _⟩)

theorem read_encode (all : ∀ x, x ∈ vs) (u : Proposal V) (c : Col V)
    (hc : c.1.length ≤ r) :
    decode (bitBound vs.length r) (unpack (encode vs r u)) c =
    decode (bitBound vs.length r) u c := by
  have one : 1 ≤ 2^(bitBound vs.length r) := Nat.one_le_pow _ _ (by decide)
  simp only [decode,unpack,getNum,encode,read_map _ _ _ ((columns_spec all r c).mpr hc)]
  rw [max_eq_right (le_min one (le_max_left 1 u.1)),min_eq_right (min_le_left _ _),
    ← min_assoc, min_eq_left (min_le_left _ _)]

abbrev Routine (xs : List V) (r : ℕ) := List (Row V) → Packet xs r

def Succeeds (proc : Routine vs r) (pos neg : V → Finset V) :=
  ∀ B ≤ vs.length,
    let rs := rows vs pos neg B r
    let pass (p : Packet vs r) := check (decode (bitBound vs.length r) (unpack p)) rs
    (∃ p, pass p = true) → pass (proc rs) = true

theorem routine_finds (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (proc : Routine vs r) (pos neg : V → Finset V) (ok : Succeeds proc pos neg) :
    Finds (fun rs => unpack (proc rs)) vs pos neg r := by
  intro B hb rs feasible
  obtain ⟨u,pass⟩ := feasible
  apply ok B hb
  refine ⟨encode vs r u,?_⟩
  change check _ rs = true
  rw [check,List.all_eq_true] at pass ⊢
  intro row hr
  have eq : row.terms.map (fun t => (t.1 : ℚ) *
      decode (bitBound vs.length r) (unpack (encode vs r u)) t.2) =
      row.terms.map (fun t => (t.1 : ℚ) * decode (bitBound vs.length r) u t.2) := by
    apply List.map_congr_left
    intro t ht
    rw [read_encode all u t.2 ((rows_small all nd pos neg B r hb row hr).2.2 t ht).2]
  rw [eq]
  exact pass row hr

open Rate in
omit [DecidableEq V] in
/-- Fixed-width encoding budget, including the shared denominator. -/
theorem packet_bits (p : Packet vs r) :
    (p.2.val.length+1)*(bitBound vs.length r+1) ≤ (vs.length+524288)^(9*r+18) := by
  let M := vs.length+524288
  have two : 2 ≤ M := by unfold M; omega
  have base : vs.length ≤ M^1 := small (by unfold M; omega)
  have one : 1 ≤ M^0 := by simp
  have cols := times (raise (plus two (raise base 2) one) r) (raise base 4)
  have out := times (plus two ((columns_bound vs r).trans cols) one)
    (plus two (bits_power vs.length r) one)
  rw [p.2.property]
  exact out.trans (Nat.pow_le_pow_right (by omega)
    (by rw [show max (1*2 : ℕ) 0 + 1 = 3 by decide]; omega))

#print axioms packet_bits
#print axioms packet_size
#print axioms read_encode
#print axioms routine_finds
end CorrelationClustering.Astra.Exec
