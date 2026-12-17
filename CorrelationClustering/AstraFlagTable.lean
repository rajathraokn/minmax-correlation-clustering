import CorrelationClustering.AstraFlagRead

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def chargedChild (xs : List (Fin n)) (tab : List (Finset (Fin n) × Result (Fin n)))
    (P : Finset (Fin n)) (v : Fin n) :=
  let z := maskScan xs P tab
  match z.1 with
  | none => (v,z.2)
  | some a =>
    let t := chargedLabel (fun i => some (a.1 i)) v
    (t.1.getD v,z.2+t.2)

theorem chargedChild_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (tab : List (Finset (Fin n) × Result (Fin n))) (P : Finset (Fin n)) (v : Fin n) :
    (chargedChild xs tab P v).1 = (lookupCount (id,0) P tab).1.1 v ∧
    (chargedChild xs tab P v).2 ≤ tab.length*maskCap xs.length + (n+2)^8 := by
  have e := (maskChild_spec all tab P v).1
  have b := (maskScan_spec all P tab).2
  rw [← e]
  simp only [chargedChild,maskChild]
  cases (maskScan xs P tab).1 with
  | none => exact ⟨rfl,b.trans (Nat.le_add_right _ _)⟩
  | some z => exact ⟨rfl,Nat.add_le_add b (chargedLabel_spec (fun i => some (z.1 i)) v).2⟩

#print axioms chargedChild_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def chargedEntry (xs : List (Fin n)) (U : Finset (Fin n)) (p : Pass (Fin n))
    (tab : ChildTable n) (v : Fin n) :=
  let look := chargedLabel p.1
  let i := look v
  let active := classScan xs p.2 look v
  if active.1.Nonempty then
    let s := classScan xs U look v
    let z := chargedChild xs tab s.1 v
    ((i.1,z.1),i.2+active.2+s.2+z.2)
  else ((i.1,v),i.2+active.2)

theorem chargedEntry_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (p : Pass (Fin n)) (tab : ChildTable n) (len : tab.length ≤ xs.length)
    (v : Fin n) :
    (chargedEntry xs U p tab v).1 = (keyEntry U p (childView tab) v).1 ∧
    (chargedEntry xs U p tab v).2 ≤ entryCap xs.length := by
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have s : n.size ≤ xs.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  have look := chargedLabel_spec p.1
  have scan (T : Finset (Fin n)) := classScan_spec all nd T _ _ _ look v
  have fee (T : Finset (Fin n)) : (classScan xs T (chargedLabel p.1) v).2 ≤ scanCap xs.length := by
    apply (scan T).2.trans
    have := Ratio.size_bound all T
    unfold vertexFee scanCap
    gcongr
  have cost := (look v).2.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) 8)
  have active : (classScan xs p.2 (chargedLabel p.1) v).1.Nonempty ↔ ∃ c ∈ p.2, p.1 c = p.1 v := by
    simp only [(scan p.2).1,Finset.Nonempty,Finset.mem_filter]
  simp only [chargedEntry,keyEntry,active,(look v).1,(scan U).1]
  split
  · obtain ⟨eq,b⟩ := chargedChild_spec all tab (U.filter (fun w => p.1 w = p.1 v)) v
    refine ⟨by rw [eq]; rfl,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cost
      (fee p.2)) (fee U)) (b.trans ?_)⟩
    gcongr
  · exact ⟨rfl,(Nat.add_le_add cost (fee p.2)).trans (by unfold entryCap; omega)⟩

#print axioms chargedEntry_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def marksFee (m : ℕ) := m*entryCap m + m*flagFee m

def flagMarks (xs : List (Fin n)) (U : Finset (Fin n)) (p : Pass (Fin n))
    (tab : ChildTable n) :=
  let keys := tabulate xs (chargedEntry xs U p tab) (fun v => (none,v))
  let flags := tabulate xs (flagCell xs p.2 keys.1) (fun _ => none)
  (flags.1,keys.2+flags.2)

theorem flagMarks_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (p : Pass (Fin n)) (tab : ChildTable n) (len : tab.length ≤ xs.length) :
    (flagMarks xs U p tab).1 = (markTable xs U p (childView tab)).1 ∧
    (flagMarks xs U p tab).2 ≤ marksFee xs.length := by
  let key := chargedEntry xs U p tab
  let old := keyEntry U p (childView tab)
  let K := (tabulate xs key (fun v => (none,v))).1
  have same : K = (tabulate xs old (fun v => (none,v))).1 :=
    tabulate_value xs key old _ (fun v => (chargedEntry_spec all nd U p tab len v).1)
  have b := (tabulate_spec all key (fun v => (none,v)) (fun v => (old v).1)
    _ (chargedEntry_spec all nd U p tab len)).2
  have a := (tabulate_spec all (flagCell xs p.2 K) (fun _ => none)
    (fun v => if ∃ c ∈ p.2, K c = K v then some (K v) else none) _ (flagCell_spec all p.2 K)).2
  refine ⟨?_,Nat.add_le_add b a⟩
  unfold flagMarks markTable
  dsimp only
  apply tabulate_value
  intro v
  change (flagCell xs p.2 K v).1 = _
  rw [(flagCell_spec all p.2 K v).1,same]

#print axioms flagMarks_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Load the flags for one vertex, in pass order. -/
def flagRow (rows : List ((Fin n → Mark (Fin n)) × ℕ)) (v : Fin n) :=
  let parts := rows.map fun t => flagRead t.1 v
  (parts.map Prod.fst,(parts.map Prod.snd).sum)

theorem flagRow_spec (rows : List ((Fin n → Mark (Fin n)) × ℕ)) (v : Fin n) :
    (flagRow rows v).1 = rows.map (fun t => t.1 v) ∧
    (flagRow rows v).2 ≤ rows.length * pairFee n := by
  simp only [flagRow,List.map_map,Function.comp_def,fun f => (flagRead_spec f v).1]
  exact ⟨trivial,Words.sum_le_length _ _ _ (fun t _ => (flagRead_spec t.1 v).2)⟩

#print axioms flagRow_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def codesFee (m : ℕ) := marksFee m + 3*m*pairFee m

/-- Prepay one complete row load for the heavy filter and two for labelTable
(the entries and the probes). Every load includes a full rebuild. -/
def flagCodes (xs : List (Fin n)) (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (tab : ChildTable n) :=
  let rows := ps.map (fun p => flagMarks xs U p tab)
  (fun v => (flagRow rows v).1,
   (rows.map Prod.snd).sum + 3*(xs.map (fun v => (flagRow rows v).2)).sum)

theorem flagCodes_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (ps : List (Pass (Fin n))) (tab : ChildTable n)
    (len : tab.length ≤ xs.length) :
    (flagCodes xs U ps tab).1 = (codeTable xs U ps (childView tab)).1 ∧
    (flagCodes xs U ps tab).2 ≤ ps.length*codesFee xs.length := by
  let rows := ps.map fun p => flagMarks xs U p tab
  have h (p) := flagMarks_spec all nd U p tab len
  constructor
  · simp only [flagCodes,codeTable,memo_eq all,fun v => (flagRow_spec rows v).1,
      List.map_map,Function.comp_def,fun p => (h p).1,rows]
  · have c : (rows.map Prod.snd).sum ≤ ps.length * marksFee xs.length := by
      simp only [rows,List.map_map,Function.comp_def]
      exact Words.sum_le_length _ _ _ (fun p _ => (h p).2)
    have d := Words.sum_le_length xs (fun v => (flagRow rows v).2) _
      (fun v _ => (flagRow_spec rows v).2)
    apply (Nat.add_le_add c (Nat.mul_le_mul_left 3 d)).trans
    have le : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
    have fee : pairFee n ≤ pairFee xs.length := by unfold pairFee; gcongr
    rw [show rows.length = ps.length from List.length_map _]
    unfold codesFee
    rw [Nat.mul_add]
    apply Nat.add_le_add_left
    calc
      _ ≤ 3*(xs.length*(ps.length*pairFee xs.length)) := by gcongr
      _ = _ := by ring

#print axioms flagCodes_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
