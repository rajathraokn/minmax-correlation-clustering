import CorrelationClustering.AstraLightTrace
import CorrelationClustering.AstraIndexedLayer
import CorrelationClustering.AstraTraceControl

/- Claude Code, proposal i. Counts are for modeled events. -/

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- indexedScore and indexedWindow both call neighbors j and drop its meter. At every tick
the scan evaluates, and at the tick it returns (or the default 0), that work is at most
20r+7. -/
theorem neighbors_ticks (p : ℕ → (Bool × ℕ) × ℕ) (r : ℕ) :
    (∀ j ∈ ticks r, (neighbors j).2 ≤ 20*r+7) ∧
    (neighbors ((meterScan p (ticks r)).1.1.1.getD 0)).2 ≤ 20*r+7 := by
  have tk : ∀ j ∈ ticks r, j ≤ 4*r := by
    intro j hj
    simp only [ticks,List.mem_map,List.mem_range] at hj
    obtain ⟨i,hi,rfl⟩ := hj
    simp only [midpoint_spec]
    omega
  have nb : ∀ j, (neighbors j).2 ≤ 5*j+7 := by
    intro j
    have a := (neighbors_spec j).2
    have b : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have found : ∀ js : List ℕ, (meterScan p js).1.1.1 = none ∨
      ∃ j ∈ js, (meterScan p js).1.1.1 = some j := by
    intro js
    induction js with
    | nil => simp [meterScan]
    | cons j js ih =>
      simp only [meterScan]
      split_ifs
      · exact Or.inr ⟨j,List.mem_cons_self,rfl⟩
      · rcases ih with h | ⟨i,hi,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i,List.mem_cons_of_mem _ hi,h⟩
  refine ⟨fun j hj => (nb j).trans (by have := tk j hj; omega),?_⟩
  rcases found (ticks r) with h | ⟨j,hj,h⟩
  · rw [h]
    have := nb 0
    simp only [Option.getD_none]
    omega
  · rw [h]
    have := nb j
    have := tk j hj
    simp only [Option.getD_some]
    omega

#print axioms neighbors_ticks
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- Ratio.order returns at most its candidates plus its fuel. -/
theorem order_length (xs : List V) (bad outer : V → Finset V) (k : ℕ) (rest : List V)
    (T : Finset V) : (Ratio.order xs bad outer k rest T).1.1.length ≤ rest.length + k := by
  induction k generalizing rest T with
  | zero => simp [Ratio.order]
  | succ k ih =>
    simp only [Ratio.order]
    split
    · dsimp only
      omega
    · rename_i c _
      have a := ih (rest.erase c) (T.filter fun x => c ∉ outer x)
      have e : (rest.erase c).length ≤ rest.length := List.length_erase_le
      dsimp only
      simp only [List.length_cons]
      omega

#print axioms order_length
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- The order meterSort returns on edgeProbe does not depend on the probe charges. -/
theorem indexedTree_order (get : Fin n → Fin n → ℚ × ℕ) (k : ℕ) (ls : List (Fin n × Fin n)) :
    (meterSort (edgeProbe get) k ls).1 = sortCount (fun a b => (edgeProbe get a b).1) k ls := by
  refine (meterSort_spec (edgeProbe get)
    (Finset.univ.sum (fun a => Finset.univ.sum (fun b => (edgeProbe get a b).2)))
    (fun a b => ?_) k ls).1
  exact (Finset.single_le_sum (f := fun b => (edgeProbe get a b).2) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)).trans (Finset.single_le_sum
      (f := fun a => Finset.univ.sum (fun b => (edgeProbe get a b).2)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a))

#print axioms indexedTree_order
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- indexedPack with its control: per vertex an instrumented select over the current packing,
the emptiness test, the insert walk and three frames. -/
def packTrace (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) :
    List (Fin n) → ((Finset (Fin n) × ℕ) × ℕ) × ℕ
  | [] => (((∅,0),0),1)
  | x::rest =>
    let t := packTrace xs get u rest
    let Q := t.1.1.1
    let s := selectTrace xs Q (fun y => probeAt get 2 (256*u) y x) (fun _ => 0)
    (((if decide s.1.1.Nonempty then Q else insert x Q,t.1.1.2+2*Q.card),t.1.2+s.1.2),
      t.2 + s.2 + 2 + (Q.card+1) + 3)

theorem packTrace_fst (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (ls : List (Fin n)) :
    (packTrace xs get u ls).1 = indexedPack xs get u ls := by
  induction ls with
  | nil => rfl
  | cons x rest ih =>
    simp only [packTrace,indexedPack,meterAny,selectTrace_fst,ih]

#print axioms packTrace_fst
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

theorem packTrace_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (get : Fin n → Fin n → ℚ × ℕ)
    (u : ℕ) (ls : List (Fin n)) :
    (packTrace xs get u ls).2 ≤ ls.length * (selectCap xs.length xs.length + xs.length + 6) + 1 := by
  induction ls with
  | nil => simp [packTrace]
  | cons x rest ih =>
    have hQ := Ratio.size_bound all (packTrace xs get u rest).1.1.1
    have s := selectTrace_le xs (packTrace xs get u rest).1.1.1
      (fun y => probeAt get 2 (256*u) y x) (fun _ => 0)
    simp only [List.map_const',List.sum_replicate,smul_eq_mul,mul_zero,add_zero] at s
    have c : selectCap xs.length (packTrace xs get u rest).1.1.1.card ≤
        selectCap xs.length xs.length := by
      unfold selectCap
      gcongr
    have e : (rest.length+1)*(selectCap xs.length xs.length + xs.length + 6) =
        rest.length*(selectCap xs.length xs.length + xs.length + 6) +
          (selectCap xs.length xs.length + xs.length + 6) := by ring
    simp only [packTrace,List.length_cons]
    rw [e]
    omega

#print axioms packTrace_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- One row of indexedJoin's hit set: an instrumented select over S whose test first walks U. -/
def joinRow (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n)) (u : ℕ)
    (a : Fin n) : (Finset (Fin n) × ℕ) × ℕ :=
  selectTrace xs S (fun b =>
    if b ∈ U then (false,0) else
    let r := get b a
    let z := test r.1 1 (4*u)
    (z.1.2,z.2+r.2)) (fun _ => U.card+1)

/-- indexedJoin's hit pass, instrumented: the outer select over U, each row's inner select and
its emptiness test. -/
def joinTrace (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n)) (u : ℕ) :
    (Finset (Fin n) × ℕ) × ℕ :=
  selectTrace xs U (fun a => (decide (joinRow xs get S U u a).1.1.Nonempty,(joinRow xs get S U u a).1.2))
    (fun a => (joinRow xs get S U u a).2 + 2)

/-- The instrumented pass returns indexedJoin's own hit set and probe charges, so indexedJoin is
labelTable on that set. -/
theorem joinTrace_join (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n))
    (u : ℕ) (p : Fin n → Option (Fin n)) (f : Fin n → Fin n) :
    indexedJoin xs get S U u p f =
      (((labelTable xs (attach U p f (fun x => x ∈ (joinTrace xs get S U u).1.1.image f))).1,
        (labelTable xs (attach U p f (fun x => x ∈ (joinTrace xs get S U u).1.1.image f))).2 +
          U.card*S.card),(joinTrace xs get S U u).1.2) := by
  have row : ∀ a, (decide (joinRow xs get S U u a).1.1.Nonempty,(joinRow xs get S U u a).1.2) =
      meterAny xs S (fun b =>
        if b ∈ U then (false,0) else
        let r := get b a
        let z := test r.1 1 (4*u)
        (z.1.2,z.2+r.2)) := by
    intro a
    unfold joinRow
    rw [selectTrace_fst]
    rfl
  have e : (joinTrace xs get S U u).1 = meterSelect xs U (fun a => meterAny xs S (fun b =>
      if b ∈ U then (false,0) else
      let r := get b a
      let z := test r.1 1 (4*u)
      (z.1.2,z.2+r.2))) := by
    unfold joinTrace
    rw [selectTrace_fst]
    congr 1
    funext a
    exact row a
  unfold indexedJoin
  rw [e]

#print axioms joinTrace_join
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

def joinCap (N : ℕ) := selectCap N N + N*(selectCap N N + N*(N+1) + 2)

theorem joinTrace_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (get : Fin n → Fin n → ℚ × ℕ)
    (S U : Finset (Fin n)) (u : ℕ) :
    (joinTrace xs get S U u).2 ≤ joinCap xs.length := by
  have hU := Ratio.size_bound all U
  have hS := Ratio.size_bound all S
  have cap : ∀ c, c ≤ xs.length → selectCap xs.length c ≤ selectCap xs.length xs.length := by
    intro c hc
    unfold selectCap
    gcongr
  have row : ∀ a, (joinRow xs get S U u a).2 + 2 ≤
      selectCap xs.length xs.length + xs.length*(xs.length+1) + 2 := by
    intro a
    unfold joinRow
    dsimp only
    have s := selectTrace_le xs S (fun b =>
      if b ∈ U then (false,0) else
      let r := get b a
      let z := test r.1 1 (4*u)
      (z.1.2,z.2+r.2)) (fun _ => U.card+1)
    simp only [List.map_const',List.sum_replicate,smul_eq_mul] at s
    have l := (meterSelect_card xs S (fun _ => (false,0))).2
    have m := Nat.mul_le_mul l (Nat.add_le_add_right hU 1)
    have := cap S.card hS
    omega
  have outer := selectTrace_le xs U
    (fun a => (decide (joinRow xs get S U u a).1.1.Nonempty,(joinRow xs get S U u a).1.2))
    (fun a => (joinRow xs get S U u a).2 + 2)
  have sum := map_sum_le (enumerate xs U) _ _ row
  have l2 := (meterSelect_card xs U (fun _ => (false,0))).2
  have m2 := Nat.mul_le_mul_right (selectCap xs.length xs.length + xs.length*(xs.length+1) + 2) l2
  have c2 := cap U.card hU
  unfold joinTrace joinCap
  omega

#print axioms joinTrace_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- Control of indexedWindow: the dropped neighbors meter, the two memo tables (rows, keys,
charges), one instrumented ball per vertex for each table, and per vertex of the second
table the difference outer x \ b, a List.diff that erases each of b's elements from outer x. -/
def windowTraceControl (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n))
    (j L : ℕ) : ℕ :=
  let z := (neighbors j).1
  let outer := meterMemo xs (indexedBall xs get U z.2 L) (fun _ => ∅)
  (neighbors j).2 + 6*(xs.length+1) +
    (xs.map (fun x => (selectTrace xs U (fun y => probeAt get z.2 L x y) (fun _ => 0)).2)).sum +
    (xs.map (fun x => (selectTrace xs U (fun y => probeAt get z.1 L x y) (fun _ => 0)).2 +
      ((indexedBall xs get U z.1 L x).1.card * ((outer.1 x).card + 1) + 1))).sum

def windowCap (N : ℕ) := 6*(N+1) + N*selectCap N N + N*(selectCap N N + (N*(N+1)+1))

theorem windowTraceControl_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n)) (j L : ℕ) :
    windowTraceControl xs get U j L ≤ (neighbors j).2 + windowCap xs.length := by
  have hU := Ratio.size_bound all U
  have cap : selectCap xs.length U.card ≤ selectCap xs.length xs.length := by
    unfold selectCap
    gcongr
  have one : ∀ (i : ℤ) (x : Fin n),
      (selectTrace xs U (fun y => probeAt get i L x y) (fun _ => 0)).2 ≤
        selectCap xs.length xs.length := by
    intro i x
    have := selectTrace_le xs U (fun y => probeAt get i L x y) (fun _ => 0)
    simp only [List.map_const',List.sum_replicate,smul_eq_mul,mul_zero,add_zero] at this
    omega
  have two : ∀ x, (selectTrace xs U (fun y => probeAt get (neighbors j).1.1 L x y) (fun _ => 0)).2 +
      ((indexedBall xs get U (neighbors j).1.1 L x).1.card *
        (((meterMemo xs (indexedBall xs get U (neighbors j).1.2 L) (fun _ => ∅)).1 x).card + 1) + 1) ≤
      selectCap xs.length xs.length + (xs.length*(xs.length+1)+1) := by
    intro x
    have a := one (neighbors j).1.1 x
    have c := Ratio.size_bound all
      ((meterMemo xs (indexedBall xs get U (neighbors j).1.2 L) (fun _ => ∅)).1 x)
    have e : (indexedBall xs get U (neighbors j).1.1 L x).1.card ≤ xs.length := by
      have b := meterSelect_card xs U (fun y => probeAt get (neighbors j).1.1 L x y)
      have : indexedBall xs get U (neighbors j).1.1 L x =
          meterSelect xs U (fun y => probeAt get (neighbors j).1.1 L x y) := rfl
      rw [this]
      omega
    have f := Nat.mul_le_mul e (Nat.add_le_add_right c 1)
    omega
  have s1 := map_sum_le xs _ _ (one (neighbors j).1.2)
  have s2 := map_sum_le xs _ _ two
  unfold windowTraceControl windowCap
  dsimp only
  omega

#print axioms windowTraceControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- Control of the indexed search: per evaluated tick one indexedScore (whose list work has the
shape scoreControl counts), the dropped neighbors meter and two frames. The evaluation count
is the indexed scan's own. -/
def indexedSearchControl (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (U T : Finset (Fin n)) (L p q r : ℕ) : ℕ :=
  (meterScan (indexedScore xs get U T L p q) (ticks r)).1.1.2 *
    (scoreControl xs U T + (20*r+7) + 2) + 1

theorem indexedSearchControl_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (L p q r H : ℕ)
    (hn : 16*(xs.length+1) ≤ H) (hr : 8*(r+1) ≤ H) :
    indexedSearchControl xs get U T L p q r ≤ H^4 := by
  have hU := Ratio.size_bound all U
  have hT := Ratio.size_bound all T
  have ev : (meterScan (indexedScore xs get U T L p q) (ticks r)).1.1.2 ≤ r := by
    have := meterScan_count (indexedScore xs get U T L p q) (ticks r)
    simpa [ticks] using this
  have sc : scoreControl xs U T ≤ 4*(xs.length+3)^3 := by
    have a : scoreControl xs U T ≤ (xs.length*(xs.length+3)+1) +
        xs.length*(2*(xs.length*(xs.length+3) + 2*xs.length + 3)) + (6*xs.length+6) := by
      unfold scoreControl
      gcongr
    refine a.trans ?_
    nlinarith [Nat.zero_le (xs.length^3),Nat.zero_le (xs.length^2)]
  have cube : 4*(xs.length+3)^3 + 2 ≤ (16*(xs.length+1))^3 := by
    have : (xs.length+3)^3 ≤ (3*(xs.length+1))^3 := Nat.pow_le_pow_left (by omega) 3
    nlinarith [Nat.zero_le ((xs.length+1)^3)]
  have c3 : (16*(xs.length+1))^3 ≤ H^3 := Nat.pow_le_pow_left hn 3
  have big : 16 ≤ H := by omega
  have h2 : 16*H ≤ H^2 := by rw [sq]; exact Nat.mul_le_mul_right H big
  have h3 : 16*H^2 ≤ H^3 := by rw [pow_succ' H 2]; exact Nat.mul_le_mul_right _ big
  have per : scoreControl xs U T + (20*r+7) + 2 ≤ 2*H^3 := by omega
  have m1 := Nat.mul_le_mul ev per
  have m2 : 8*(r+1)*H^3 ≤ H*H^3 := Nat.mul_le_mul_right _ hr
  have e : H^4 = H*H^3 := by ring
  have pos : 1 ≤ H^3 := Nat.one_le_pow _ _ (by omega)
  unfold indexedSearchControl
  rw [e]
  nlinarith

#print axioms indexedSearchControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- Control of indexedBranch's tree on qs: building and walking the pair list, the sort's own
control on the indexed comparison, and the Kruskal sweep over the order meterSort returns. -/
def indexedTreeSteps (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (qs : List (Fin n)) : ℕ :=
  let ps := qs.product qs
  let sorted := meterSort (edgeProbe get) ps.length ps
  (2*ps.length + qs.length + 1) + sortControl (fun a b => (edgeProbe get a b).1) ps.length ps +
    sweepControl xs sorted.1.1 ∅ id

theorem indexedTreeSteps_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (qs : List (Fin n)) (hq : qs.length ≤ xs.length) :
    indexedTreeSteps xs get qs ≤ 20*(xs.length+1)^4 := by
  have ord := indexedTree_order get (qs.product qs).length (qs.product qs)
  have sc := sortControl_le (fun a b => (edgeProbe get a b).1) (qs.product qs).length (qs.product qs)
  obtain ⟨eq,cnt⟩ := sortCount_spec (fun a b => (edgeProbe get a b).1)
    (qs.product qs).length (qs.product qs) le_rfl
  have sw := sweepControl_le all qs.toFinset
    (meterSort (edgeProbe get) (qs.product qs).length (qs.product qs)).1.1 ∅ id
    (fun q hq => by
      obtain ⟨x,y⟩ := q
      rw [ord,eq,List.mem_mergeSort] at hq
      obtain ⟨h1,h2⟩ := List.mem_product.mp hq
      exact ⟨List.mem_toFinset.mpr h1,List.mem_toFinset.mpr h2⟩)
    (kruskalInv_init _)
  have sp := (sweep_spec all (meterSort (edgeProbe get) (qs.product qs).length (qs.product qs)).1.1
    ∅ id).2
  have sl : (meterSort (edgeProbe get) (qs.product qs).length (qs.product qs)).1.1.length =
      (qs.product qs).length := by
    rw [ord,eq,List.length_mergeSort]
  rw [sl] at sp
  have lp : (qs.product qs).length = qs.length * qs.length := List.length_product qs qs
  have cnt2 : (sortCount (fun a b => (edgeProbe get a b).1) (qs.product qs).length
      (qs.product qs)).2 ≤ 4*(qs.length*qs.length)^2 := by
    rw [← lp]
    exact cnt
  have sp2 : (sweep xs (meterSort (edgeProbe get) (qs.product qs).length (qs.product qs)).1.1
      ∅ id).2 ≤ qs.length*qs.length*(2+3*xs.length) := by
    rw [← lp]
    exact sp
  have p1 : qs.length * qs.length ≤ xs.length * xs.length := Nat.mul_le_mul hq hq
  have p2 : (qs.length * qs.length)^2 ≤ (xs.length*xs.length)^2 := Nat.pow_le_pow_left p1 2
  have p3 : qs.length * qs.length * (2+3*xs.length) ≤ xs.length*xs.length*(2+3*xs.length) :=
    Nat.mul_le_mul_right _ p1
  have poly : 2*(xs.length*xs.length) + xs.length + 1 + (12*(xs.length*xs.length)^2 + 1) +
      (xs.length*xs.length*(2+3*xs.length) + 1) ≤ 20*(xs.length+1)^4 := by
    ring_nf
    omega
  unfold indexedTreeSteps
  dsimp only
  omega

#print axioms indexedTreeSteps_le
end CorrelationClustering.Astra.Exec.Bits.Radial
