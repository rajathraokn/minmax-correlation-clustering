import CorrelationClustering.AstraDeviceFernRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def vineRow (m i : ℕ) := (List.range m).map fun j => s(i,j)

theorem vine_trim (n : ℕ) (xs : List ℕ) (bound : ∀ i ∈ xs, i < n) :
    (xs.flatMap (vineRow (n+1)) ++ vineRow (n+1) n).dedup =
      (xs.flatMap (vineRow n) ++ vineRow (n+1) n).dedup := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have t : s(i,n) ∈ xs.flatMap (vineRow (n+1)) ++ vineRow (n+1) n := by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_lt (bound i List.mem_cons_self)),
        Sym2.eq_swap⟩
    have e : vineRow (n+1) i = vineRow n i ++ [s(i,n)] := by
      simp only [vineRow,List.range_succ,List.map_append,List.map_singleton]
    rw [List.flatMap_cons,List.flatMap_cons,e,List.append_assoc,List.append_assoc,
      List.singleton_append,List.dedup_append,List.dedup_cons_of_mem t,
      ih (fun j hj => bound j (List.mem_cons_of_mem _ hj)),List.append_assoc,← List.dedup_append]

def vinePairs (n : ℕ) := ((List.range n).flatMap (vineRow n)).dedup

theorem vine_step (n : ℕ) :
    vinePairs (n+1) = vinePairs n ++ vineRow (n+1) n := by
  have dis : List.Disjoint ((List.range n).flatMap (vineRow n)) (vineRow (n+1) n) := by
    intro x hx ht
    obtain ⟨i,hi,hy⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    obtain ⟨k,_,he⟩ := List.mem_map.mp ht
    rw [List.mem_range] at hi hj
    rw [Sym2.eq_iff] at he
    omega
  have nd : (vineRow (n+1) n).Nodup := (List.nodup_range).map (by
    intro x y he
    rw [Sym2.eq_iff] at he
    omega)
  rw [vinePairs,List.range_succ,List.flatMap_append,List.flatMap_singleton,
    vine_trim _ _ (fun i h => List.mem_range.mp h),dis.dedup_append,nd.dedup]
  rfl

def vineSize (m : ℕ) := m*(m+1)/2

theorem vine_length (n : ℕ) : (vinePairs n).length = vineSize n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vine_step,List.length_append,ih,vineRow,List.length_map,List.length_range]
    unfold vineSize
    have e : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
    omega

theorem vine_key (n i j : ℕ) (hi : i < n) (hj : j ≤ i) :
    (vinePairs n)[vineSize i + j]? = some s(i,j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [vine_step]
    by_cases h : i = n
    · subst i
      rw [List.getElem?_append_right (by rw [vine_length]; omega),vine_length,
        Nat.add_sub_cancel_left,vineRow,List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega),List.getElem_range]
      rfl
    · have e := ih (by omega)
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose,e]

theorem vine_pairs (n : ℕ) : fernPairs n = vinePairs n := by
  simp only [fernPairs,List.product,List.map_flatMap,List.map_map,Function.comp_def,vinePairs]
  rfl

def vineId (p : ℕ × ℕ) := vineSize (max p.1 p.2) + min p.1 p.2

theorem vine_id (n : ℕ) (p : ℕ × ℕ) (hp : p.1 < n ∧ p.2 < n) :
    fernId n p = vineId p := by
  have e : (fernPairs n)[vineId p]? = some s(p.1,p.2) := by
    rw [vine_pairs,vineId,vine_key _ _ _ (by omega) (by omega)]
    by_cases h : p.1 ≤ p.2
    · rw [max_eq_right h,min_eq_left h,Sym2.eq_swap]
    · rw [max_eq_left (by omega),min_eq_right (by omega)]
  obtain ⟨b,hb⟩ := List.getElem?_eq_some_iff.mp e
  rw [fernId,← hb]
  exact List.idxOf_getElem (List.nodup_dedup _) _ _

def vineOffset (n d : ℕ) (p : ℕ × ℕ) :=
  vineId p * ((d / (n*(n*(n*n))) - 1) / vineSize n) + 1

def vineSlots (n d : ℕ) (p : ℕ × ℕ) :=
  if p.1 < n ∧ p.2 < n then frondPlan n (vineOffset n d p) else []

theorem vine_slots (n d : ℕ) (p : ℕ × ℕ) :
    vineSlots n d p = fernDirect n d p := by
  unfold vineSlots fernDirect
  split
  next h => rw [vineOffset,vine_id n p h,fernStride,vine_pairs,vine_length]
  · rfl

def vineJob (n k Z B : ℕ) (bs : Tape) (point : List ℚ) :=
  let get := fun j => ((0:ℚ)::1::point)[j]?.getD 0
  let xs := (UnitBox.rootPlan n).map get
  let es := sprigEdges bs (128*Z) xs
  sprigRecord k Z B bs xs (es.map fun p => (vineSlots n point.length p).map get)

theorem vine_job (n k Z B : ℕ) (bs : Tape) (point : List ℚ) :
    vineJob n k Z B bs point = fernJob n k Z B bs point := by
  simp only [vineJob,fernJob,vine_slots]

theorem vine_root (G : SignedGraph (Fin n)) (r : ℕ) (hr : 0 < r) (t out : Tape)
    (run : UnitBox.RootResult (UnitBox.graphKeys (List.finRange n) G.pos G.neg r n) t out) :
    let vs := List.finRange n
    (out = UnitBox.wirePair [] t ∧ cluster G r = id) ∨
    ∃ B ≤ n, ∃ x : Fin (boxCols vs r).length → ℚ,
      roundArray vs (UnitBox.pointTable vs r x) B r = cluster G r ∧
      ∀ fee : Col (Fin n) → ℕ, out = UnitBox.wirePair (UnitBox.pointWord B x)
        (UnitBox.wireRow (denseRows (slotQuery r x fee)) ++ false::t) ∧
      ∀ (S : Finset (Fin n)) (K Z : ℕ),
        let a := nodeTask (slotQuery r x fee) S B r K Z
        ∃ H : Finset (Fin n), vineJob n a.k Z B (packedMask H) (List.ofFn x) =
          (UnitBox.wireSplit a.v).2 := by
  simpa only [vine_job] using fern_root G r hr t out run

#print axioms vine_trim
#print axioms vine_step
#print axioms vine_length
#print axioms vine_key
#print axioms vine_pairs
#print axioms vine_id
#print axioms vine_slots
#print axioms vine_job
#print axioms vine_root
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
