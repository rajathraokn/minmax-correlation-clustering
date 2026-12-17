import CorrelationClustering.AstraDeviceSplitKey

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev BitRows (n : ℕ) := List (Fin n × Tape)

/-- Charge both bit strings and the stored vertex field on each visited row. -/
def scanBits (v : Fin n) (target : Tape) : BitRows n → Fin n × ℕ
  | [] => (v,1)
  | (x,t)::rows =>
    let cost := target.length+t.length+labelWidth n+2
    if t = target then (x,cost) else
      let tail := scanBits v target rows
      (tail.1,cost+tail.2)

theorem split_scan (v : Fin n) (key : Fin n → Tape) (xs : List (Fin n)) :
    (scanBits v (key v) (xs.map fun x => (x,key x))).1 = rep xs key v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : key x = key v
    · simp [rep,scanBits,h]
    · simp [rep,scanBits,h] at ih ⊢
      exact ih

#print axioms split_scan
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem split_cost (v : Fin n) (target : Tape) (rows : BitRows n) (w : ℕ)
    (len : target.length ≤ w) (width : ∀ p ∈ rows, p.2.length ≤ w) :
    (scanBits v target rows).2 ≤ rows.length * (2*w+labelWidth n+2)+1 := by
  induction rows with
  | nil => simp [scanBits]
  | cons p rows ih =>
    obtain ⟨x,t⟩ := p
    have a : t.length ≤ w := width _ List.mem_cons_self
    have b := ih (fun q h => width q (List.mem_cons_of_mem _ h))
    rw [scanBits,List.length_cons,Nat.succ_mul]
    dsimp only
    split <;> dsimp only <;> omega

#print axioms split_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def bitAnswers (rows : BitRows n) :=
  rows.map fun p => scanBits p.1 p.2 rows

theorem split_batch (key : Fin n → Tape) (xs : List (Fin n)) (w : ℕ)
    (len : ∀ v, (key v).length ≤ w) :
    let rows := xs.map fun x => (x,key x)
    let out := bitAnswers rows
    out.map Prod.fst = xs.map (rep xs key) ∧
    (out.map Prod.snd).sum ≤ xs.length * (xs.length * (2*w+labelWidth n+2)+1) := by
  intro rows out
  constructor
  · simp only [out,bitAnswers,rows,List.map_map,Function.comp_def,split_scan]
  · have width : ∀ p ∈ rows, p.2.length ≤ w := by
      intro p hp
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
      exact len x
    have h := Words.sum_le_length rows (fun p => (scanBits p.1 p.2 rows).2)
      (rows.length * (2*w+labelWidth n+2)+1)
      (fun p hp => split_cost p.1 p.2 rows w (width p hp) width)
    have size : rows.length = xs.length := List.length_map _
    rw [size] at h
    simpa only [out,bitAnswers,List.map_map,Function.comp_def] using h

#print axioms split_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
