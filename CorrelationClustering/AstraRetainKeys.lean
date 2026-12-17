import CorrelationClustering.AstraPackedChild

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainEntry (xs : List (Fin n)) (U : Finset (Fin n)) (p : SourcePass n xs.length)
    (tab : RetainTable n) (v : Fin n) :=
  let look := wireLabel p.1.val id
  let i := look v
  let active := classScan xs p.2 look v
  if active.1.Nonempty then
    let s := classScan xs U look v
    let z := packedChild tab s.1 v
    ((i.1,z.1),i.2+active.2+s.2+z.2)
  else ((i.1,v),i.2+active.2)

theorem retainEntry_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset (Fin n)) (p : SourcePass n xs.length) (tab : RetainTable n) (len : tab.length ≤ xs.length)
    (v : Fin n) :
    (retainEntry xs U p tab v).1 = (keyEntry U (viewPass p) (childView (projectChildren tab)) v).1 ∧
    (retainEntry xs U p tab v).2 ≤ entryCap xs.length := by
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have s : n.size ≤ xs.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  have look (v : Fin n) : (wireLabel p.1.val id v).1 = (viewPass p).1 v ∧
      (wireLabel p.1.val id v).2 ≤ (n+2)^8 := by
    obtain ⟨e,b⟩ := wireLabel_spec p.1.val id (p.1.property.le.trans (retainSize nd)) v
    exact ⟨e,b⟩
  have scan (T : Finset (Fin n)) := classScan_spec all nd T _ _ _ look v
  have fee (T : Finset (Fin n)) : (classScan xs T (wireLabel p.1.val id) v).2 ≤ scanCap xs.length := by
    apply (scan T).2.trans
    have := Ratio.size_bound all T
    unfold vertexFee scanCap
    gcongr
  have cost := (look v).2.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) 8)
  have active : (classScan xs p.2 (wireLabel p.1.val id) v).1.Nonempty ↔ ∃ c ∈ p.2, (viewPass p).1 c = (viewPass p).1 v := by
    simp only [(scan p.2).1,Finset.Nonempty,Finset.mem_filter]
  simp only [retainEntry,keyEntry,show (viewPass p).2 = p.2 from rfl,active,(look v).1,(scan U).1]
  split
  · obtain ⟨eq,b⟩ := packedChild_spec all tab (U.filter (fun w => (viewPass p).1 w = (viewPass p).1 v)) v (len.trans (retainSize nd))
    refine ⟨by rw [eq],Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cost
      (fee p.2)) (fee U)) (b.trans ?_)⟩
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) 8).trans (Nat.le_add_left _ _)
  · exact ⟨rfl,(Nat.add_le_add cost (fee p.2)).trans (by unfold entryCap; omega)⟩

#print axioms retainEntry_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainKey (s : Fitted n (MarkKey n)) (x : Fin n) :=
  let t := wirePair s.val some x
  (t.1.getD (none,x),t.2)

theorem retainKey_spec (s : Fitted n (MarkKey n)) (x : Fin n) :
    (retainKey s x).1 = sourceValue s.val x ∧ (retainKey s x).2 ≤ pairFee n := by
  obtain ⟨e,b⟩ := wirePair_spec s.val some x s.property
  exact ⟨by simp only [retainKey,e]; rfl,b⟩

#print axioms retainKey_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainCompare (f : Fitted n (MarkKey n)) (a : MarkKey n) (x : Fin n) :=
  let t := retainKey f x
  let q := Words.keyTest t.1 a
  (q.1,t.2+q.2)

theorem retainCompare_spec (f : Fitted n (MarkKey n)) (a : MarkKey n) (x : Fin n) :
    ((retainCompare f a x).1 = true ↔ sourceValue f.val x = a) ∧
    (retainCompare f a x).2 ≤ pairFee n + 2*vertexFee n := by
  obtain ⟨e,p⟩ := retainKey_spec f x
  refine ⟨?_,Nat.add_le_add p (keyTest_priced _ a).2⟩
  simp only [retainCompare,e,(keyTest_priced (sourceValue f.val x) a).1]

#print axioms retainCompare_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainCell (xs : List (Fin n)) (S : Finset (Fin n)) (f : Fitted n (MarkKey n)) (v : Fin n) :=
  let t := retainKey f v
  let a := anyScan (retainCompare f t.1) (enumerate xs S)
  (if a.1 then some t.1 else none,t.2+a.2)

theorem retainCell_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (S : Finset (Fin n)) (f : Fitted n (MarkKey n)) (v : Fin n) :
    (retainCell xs S f v).1 = (if ∃ c ∈ S, sourceValue f.val c = sourceValue f.val v then some (sourceValue f.val v) else none) ∧
    (retainCell xs S f v).2 ≤ flagFee xs.length := by
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have hs : n.size ≤ xs.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  obtain ⟨e,b⟩ := retainKey_spec f v
  obtain ⟨h,c⟩ := anyScan_spec (retainCompare f (sourceValue f.val v)) _ (enumerate xs S)
    (fun x _ => (retainCompare_spec f (sourceValue f.val v) x).2)
  have ex : (anyScan (retainCompare f (sourceValue f.val v)) (enumerate xs S)).1 = true ↔ ∃ x ∈ S, sourceValue f.val x = sourceValue f.val v := by
    rw [h,any_enum all,decide_eq_true_eq]
    simp only [(retainCompare_spec f (sourceValue f.val v) _).1]
  simp only [retainCell,e,ex]
  refine ⟨trivial,(Nat.add_le_add b c).trans ?_⟩
  have len : (enumerate xs S).length ≤ xs.length := List.length_filter_le _ _
  unfold flagFee pairFee vertexFee
  gcongr

#print axioms retainCell_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
