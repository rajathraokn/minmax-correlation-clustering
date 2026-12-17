import CorrelationClustering.AstraJointCluster

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {V : Type*} [DecidableEq V]

def colTest (a b : Col V) :=
  let t := histTest a.1 b.1
  (t.1 && decide (a.2 = b.2),t.2+5)

theorem colTest_spec (a b : Col V) :
    (colTest a b).1 = decide (a = b) ∧ (colTest a b).2 ≤ 5*a.1.length+6 := by
  obtain ⟨eq,le⟩ := hist_spec a.1 b.1
  simp only [colTest,eq]
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,← Prod.ext_iff]
  · omega

/-- Test from the term side, so its history length bounds the scan.
Retain all matches, including repeated columns and cancellation. -/
def entryWord (w : ℕ) (c : Col V) : List (ℤ × Col V) → ℤ × ℕ
  | [] => (0,0)
  | (u,j)::ts =>
    let z := entryWord w c ts
    let hit := colTest j c
    let q := combine w (if hit.1 then u else 0) z.1
    (q.1,z.2+(hit.2+q.2))

def termCharge (r w : ℕ) := 5*r+6 + (w+w+1)

theorem entryWord_spec (n r : ℕ) (c : Col V) (ts : List (ℤ × Col V))
    (len : ts.length ≤ n+3)
    (sm : ∀ t ∈ ts, t.1.natAbs ≤ n+1 ∧ t.2.1.length ≤ r) :
    let w := height n
    (entryWord w c ts).1 = entry c ts ∧ (entryWord w c ts).2 ≤ ts.length * termCharge r w := by
  induction ts with
  | nil => simp [entryWord,entry]
  | cons t ts ih =>
    obtain ⟨u,j⟩ := t
    rw [List.length_cons] at len
    have tail := fun t ht => sm t (List.mem_cons_of_mem _ ht)
    obtain ⟨val,cost⟩ := ih (by omega) tail
    obtain ⟨hu,hj⟩ := sm (u,j) List.mem_cons_self
    have h := entry_bound c ts (n+1) (fun t ht => (tail t ht).1)
    rw [← Int.natCast_natAbs] at h
    have e : (entry c ts).natAbs ≤ ts.length*(n+1) := by exact_mod_cast h
    have hi : (entry c ts).natAbs < 2^height n :=
      (e.trans (Nat.mul_le_mul_right _ (by omega : ts.length ≤ n+3))).trans_lt Nat.lt_two_pow_self
    have low : n+1 ≤ height n := Nat.le_mul_of_pos_left _ (by omega : 0 < n+3)
    have a : (if c = j then u else 0).natAbs < 2^height n := by
      split
      · exact (hu.trans low).trans_lt Nat.lt_two_pow_self
      · simp
    obtain ⟨eq,b⟩ := combine_spec _ _ _ a hi
    obtain ⟨hit,d⟩ := colTest_spec j c
    have pay : (colTest j c).2 ≤ 5*r+6 := d.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hj) _)
    have sum : entry c ((u,j)::ts) = (if c = j then u else 0) + entry c ts := by
      simp only [entry,List.map_cons,List.sum_cons]
    simp only [entryWord,val,hit,decide_eq_true_eq,eq_comm (a := j),eq,sum,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,Nat.add_le_add cost (Nat.add_le_add pay b)⟩

def fillDense (xs : List V) (r : ℕ) (rs : List (Row V)) (w : ℕ) :=
  let t := charged (indices rs) (fun _ : Vars xs r => (0 : ℤ)) fun l =>
    charged (keys xs r) 0 fun j => entryWord w j.1 l.1.terms
  (Matrix.of t.1,t.2)

theorem fillDense_spec {xs : List V} (r : ℕ)
    (rs : List (Row V)) (sm : Small xs.length r rs) :
    let w := height xs.length
    let z := fillDense xs r rs w
    z.1 = dense xs r rs ∧
    z.2 ≤ rs.length * ((keys xs r).length * ((xs.length+3)*termCharge r w)) := by
  have one (l : Ids rs) (j : Vars xs r) :=
    entryWord_spec xs.length r j.1 l.1.terms
      (sm l.1 (List.mem_toFinset.mp l.2)).1 (sm l.1 (List.mem_toFinset.mp l.2)).2.2
  constructor
  · simp only [fillDense,charged_eq (indices_all rs),charged_eq (keys_all xs r),dense]
    exact Matrix.ext fun i j => (one i j).1
  · rw [← indices_size rs]
    apply charged_cost
    intro l
    apply charged_cost
    intro j
    exact (one l j).2.trans (Nat.mul_le_mul_right _ (sm l.1 (List.mem_toFinset.mp l.2)).1)

#print axioms entryWord_spec
#print axioms fillDense_spec
end CorrelationClustering.Astra.Exec.Bits

namespace CorrelationClustering.Astra.DenseTest
open LP Exec.Bits

def a : Col (Fin 2) := ([],0,1,1,0)
def b : Col (Fin 2) := ([s(0,1)],0,1,1,0)
#guard (entryWord 6 a [(3,a),(-8,b),(-1,a)]).1 == 2
#guard (entryWord 6 a [(3,a),(-3,a)]).1 == 0
#guard (entryWord 6 b [(3,a),(-8,b),(-1,a)]).1 == -8
#guard (entryWord 6 b []).2 == 0
end CorrelationClustering.Astra.DenseTest
