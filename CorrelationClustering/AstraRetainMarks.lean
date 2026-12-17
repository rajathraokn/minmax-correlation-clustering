import CorrelationClustering.AstraRetainKeys

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

variable {A : Type}

/-- Keep the rows from this tabulation, with the length bound used at each read. -/
def fitTab {xs : List (Fin n)} (nd : xs.Nodup) (f : Fin n → A × ℕ) (g : Fin n → A) :
    Fitted n A × ℕ :=
  let t := sourceTab xs f g
  (⟨t.1,(sourceTab_spec xs f g).2.le.trans (retainSize nd)⟩,t.2)

theorem fitTab_spec {xs : List (Fin n)} (nd : xs.Nodup) (f : Fin n → A × ℕ) (g : Fin n → A) :
    let a := fitTab nd f g
    (sourceValue a.1.val,a.2) = tabulate xs f g := by
  rfl

#print axioms fitTab_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainMarks {xs : List (Fin n)} (nd : xs.Nodup) (U : Finset (Fin n))
    (p : SourcePass n xs.length) (tab : RetainTable n) :=
  let keys := fitTab nd (retainEntry xs U p tab) (fun v => (none,v))
  let flags := fitTab nd (retainCell xs p.2 keys.1) (fun _ => none)
  (flags.1,keys.2+flags.2)

theorem retainMarks_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (p : SourcePass n xs.length) (tab : RetainTable n)
    (len : tab.length ≤ xs.length) :
    sourceValue (retainMarks nd U p tab).1.val =
      (markTable xs U (viewPass p) (childView (projectChildren tab))).1 ∧
    (retainMarks nd U p tab).2 ≤ marksFee xs.length := by
  let key := retainEntry xs U p tab
  let old := keyEntry U (viewPass p) (childView (projectChildren tab))
  let K := (fitTab nd key (fun v => (none,v))).1
  have same : sourceValue K.val = (tabulate xs old (fun v => (none,v))).1 :=
    tabulate_value xs key old _ (fun v => (retainEntry_spec all nd U p tab len v).1)
  have b := (tabulate_spec all key (fun v => (none,v)) (fun v => (old v).1)
    _ (retainEntry_spec all nd U p tab len)).2
  have a := (tabulate_spec all (retainCell xs p.2 K) (fun _ => none) _
    _ (retainCell_spec all p.2 K)).2
  refine ⟨?_,Nat.add_le_add b a⟩
  change (tabulate xs (retainCell xs p.2 K) (fun _ => none)).1 = _
  unfold markTable
  dsimp only
  apply tabulate_value
  intro v
  rw [(retainCell_spec all p.2 K v).1,same]
  rfl

#print axioms retainMarks_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainRow (rows : List (Fitted n (Mark (Fin n)) × ℕ)) (v : Fin n) :=
  let parts := rows.map fun t => wirePair t.1.val id v
  (parts.map Prod.fst,(parts.map Prod.snd).sum)

theorem retainRow_spec (rows : List (Fitted n (Mark (Fin n)) × ℕ)) (v : Fin n) :
    (retainRow rows v).1 = rows.map (fun t => sourceValue t.1.val v) ∧
    (retainRow rows v).2 ≤ rows.length * pairFee n := by
  have read (s : Fitted n (Mark (Fin n))) := wirePair_spec s.val id v s.property
  simp only [retainRow,List.map_map,Function.comp_def,fun s => (read s).1,id_eq]
  exact ⟨trivial,Words.sum_le_length _ _ _ (fun t _ => (read t.1).2)⟩

#print axioms retainRow_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Prepay one complete row load for the heavy filter and two for labelTable
(the entries and the probes). Every load includes a full rebuild. -/
def retainCodes {xs : List (Fin n)} (nd : xs.Nodup) (U : Finset (Fin n)) (ps : List (SourcePass n xs.length))
    (tab : RetainTable n) :=
  let rows := ps.map (fun p => retainMarks nd U p tab)
  (fun v => (retainRow rows v).1,
   (rows.map Prod.snd).sum + 3*(xs.map (fun v => (retainRow rows v).2)).sum)

theorem retainCodes_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (ps : List (SourcePass n xs.length)) (tab : RetainTable n)
    (len : tab.length ≤ xs.length) :
    (retainCodes nd U ps tab).1 = (codeTable xs U (ps.map viewPass) (childView (projectChildren tab))).1 ∧
    (retainCodes nd U ps tab).2 ≤ ps.length*codesFee xs.length := by
  let rows := ps.map fun p => retainMarks nd U p tab
  have h (p) := retainMarks_spec all nd U p tab len
  constructor
  · simp only [retainCodes,codeTable,memo_eq all,fun v => (retainRow_spec rows v).1,
      List.map_map,Function.comp_def,fun p => (h p).1,rows]
  · have c : (rows.map Prod.snd).sum ≤ ps.length * marksFee xs.length := by
      simp only [rows,List.map_map,Function.comp_def]
      exact Words.sum_le_length _ _ _ (fun p _ => (h p).2)
    have d := Words.sum_le_length xs (fun v => (retainRow rows v).2) _
      (fun v _ => (retainRow_spec rows v).2)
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

#print axioms retainCodes_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
