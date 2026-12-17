import CorrelationClustering.AstraMaskRead

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

abbrev ChildTable (n : ℕ) := List (Finset (Fin n) × Result (Fin n))

def childView (tab : ChildTable n) (P : Finset (Fin n)) : Result (Fin n) :=
  let z := lookupCount (id,0) P tab
  (z.1.1,z.2)

def scanCap (m : ℕ) := (m+1)*((m+2)^8+(m+m+3))

def entryCap (m : ℕ) := (m+2)^8 + scanCap m + scanCap m + (m*maskCap m+(m+2)^8)

def maskEntry (xs : List (Fin n)) (U : Finset (Fin n)) (p : Pass (Fin n))
    (tab : ChildTable n) (v : Fin n) :=
  let look := tapeLabel p.1
  let i := look v
  let active := classScan xs p.2 look v
  if active.1.Nonempty then
    let s := classScan xs U look v
    let z := maskChild xs tab s.1 v
    ((i.1,z.1),i.2+active.2+s.2+z.2)
  else ((i.1,v),i.2+active.2)

theorem maskEntry_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (p : Pass (Fin n)) (tab : ChildTable n) (len : tab.length ≤ xs.length)
    (v : Fin n) :
    (maskEntry xs U p tab v).1 = (keyEntry U p (childView tab) v).1 ∧
    (maskEntry xs U p tab v).2 ≤ entryCap xs.length := by
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have s : n.size ≤ xs.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  have look := tapeLabel_spec p.1
  have scan (T : Finset (Fin n)) := classScan_spec all nd T _ _ _ look v
  have fee (T : Finset (Fin n)) : (classScan xs T (tapeLabel p.1) v).2 ≤ scanCap xs.length := by
    apply (scan T).2.trans
    have := Ratio.size_bound all T
    unfold vertexFee scanCap
    gcongr
  have cost := (look v).2.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) 8)
  have active : (classScan xs p.2 (tapeLabel p.1) v).1.Nonempty ↔ ∃ c ∈ p.2, p.1 c = p.1 v := by
    simp only [(scan p.2).1,Finset.Nonempty,Finset.mem_filter]
  simp only [maskEntry,keyEntry,active,(look v).1,(scan U).1]
  split
  · obtain ⟨eq,b⟩ := maskChild_spec all tab (U.filter (fun w => p.1 w = p.1 v)) v
    refine ⟨by rw [eq]; rfl,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cost
      (fee p.2)) (fee U)) (b.trans ?_)⟩
    gcongr
  · exact ⟨rfl,(Nat.add_le_add cost (fee p.2)).trans (by unfold entryCap; omega)⟩

#print axioms maskEntry_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def maskMarks (xs : List (Fin n)) (U : Finset (Fin n)) (p : Pass (Fin n))
    (tab : ChildTable n) :=
  let keys := tabulate xs (maskEntry xs U p tab) (fun v => (none,v))
  let flags := tabulate xs (fun v =>
    (if ∃ c ∈ p.2, keys.1 c = keys.1 v then some (keys.1 v) else none,p.2.card))
      (fun _ => none)
  (flags.1,keys.2)

theorem maskMarks_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (p : Pass (Fin n)) (tab : ChildTable n) (len : tab.length ≤ xs.length) :
    (maskMarks xs U p tab).1 = (markTable xs U p (childView tab)).1 ∧
    (maskMarks xs U p tab).2 ≤ xs.length * entryCap xs.length := by
  have h := maskEntry_spec all nd U p tab len
  obtain ⟨eq,b⟩ := tabulate_spec all (maskEntry xs U p tab) (fun v => (none,v))
    (fun v => (keyEntry U p (childView tab) v).1) _ h
  refine ⟨?_,b⟩
  have old : (tabulate xs (keyEntry U p (childView tab)) (fun v => (none,v))).1 =
      fun v => (keyEntry U p (childView tab) v).1 := by
    funext v
    exact congrArg Prod.fst (fetch_map ((none,v),0) (keyEntry U p (childView tab)) xs v (all v))
  simp only [maskMarks,markTable,eq,old]

#print axioms maskMarks_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def maskCodes (xs : List (Fin n)) (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (tab : ChildTable n) :=
  let rows := ps.map (fun p => maskMarks xs U p tab)
  (memo xs (fun v => rows.map (fun t => t.1 v)) (fun _ => []),(rows.map Prod.snd).sum)

theorem maskCodes_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (ps : List (Pass (Fin n))) (tab : ChildTable n)
    (len : tab.length ≤ xs.length) :
    (maskCodes xs U ps tab).1 = (codeTable xs U ps (childView tab)).1 ∧
    (maskCodes xs U ps tab).2 ≤ ps.length*(xs.length * entryCap xs.length) := by
  have h (p) := maskMarks_spec all nd U p tab len
  simp only [maskCodes,codeTable,List.map_map,Function.comp_def,fun p => (h p).1]
  exact ⟨trivial,Words.sum_le_length _ _ _ (fun p _ => (h p).2)⟩

#print axioms maskCodes_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
