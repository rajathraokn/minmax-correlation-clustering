import CorrelationClustering.AstraIndexedFilters
import CorrelationClustering.AstraIndexedTree
import CorrelationClustering.AstraTraceExecute

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

def indexedWindow (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n)) (j L : ℕ) :=
  let z := (neighbors j).1
  let outer := meterMemo xs (indexedBall xs get U z.2 L) (fun _ => ∅)
  let bad := meterMemo xs (fun x =>
    let b := indexedBall xs get U z.1 L x
    (outer.1 x \ b.1,b.2)) (fun _ => ∅)
  ((bad.1,outer.1),outer.2+bad.2)

theorem indexedWindow_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (m k Z : ℕ) (U : Finset (Fin n)) (j L : ℕ)
    (hj : j ≤ 4*m ∨ j ≤ 8*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let d := (readMatrix xs read).1
    let a := indexedWindow xs (meterMatrix xs read).1 U j L
    let z := (neighbors j).1
    let outer := memo xs (ball d U z.2 L) (fun _ => ∅)
    a.1 = (memo xs (fun x => outer x \ ball d U z.1 L x) (fun _ => ∅),outer) ∧
    a.2 ≤ xs.length * (2*U.card) * (room xs d m k Z)^4 := by
  intro d
  unfold d
  intro a z outer
  let C := U.card*(room xs (readMatrix xs read).1 m k Z)^4
  have high := indexedBall_spec all nd read m k Z U z.2 L (by
    simp only [z,(neighbors_spec j).1]; omega) hl
  have low := indexedBall_spec all nd read m k Z U z.1 L (by
    simp only [z,(neighbors_spec j).1]; omega) hl
  let out := meterMemo xs (indexedBall xs (meterMatrix xs read).1 U z.2 L) (fun _ => ∅)
  obtain ⟨eq,u⟩ := meterMemo_spec xs _ _ (fun _ => ∅) C high
  have eq' : out.1 = outer := eq
  obtain ⟨e,v⟩ := meterMemo_spec xs
    (fun x => (out.1 x \ (indexedBall xs (meterMatrix xs read).1 U z.1 L x).1,(indexedBall xs (meterMatrix xs read).1 U z.1 L x).2))
    (fun x => outer x \ ball (readMatrix xs read).1 U z.1 L x) (fun _ => ∅) C
    (fun x => ⟨by simp only [eq',(low x).1],(low x).2⟩)
  refine ⟨Prod.ext e eq', (Nat.add_le_add u v).trans ?_⟩
  unfold C
  exact le_of_eq (by ring)

def indexedPartition (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (points : List (Fin n)) (T : Finset (Fin n))
    (r L p q : ℕ) :=
  let U := points.toFinset
  let a := meterScan (indexedScore xs get U T L p q) (ticks r)
  let j := a.1.1.1.getD 0
  let w := indexedWindow xs get U j L
  let b := Ratio.order xs w.1.1 w.1.2 points.length points T
  let cs := b.1
  let labels := indexedLabels xs get cs.1 j L
  let good := T.filter (fun x => fails (w.1.1 x) (w.1.2 x) cs.1 = 0)
  let accesses := a.1.1.2 * (T.card * (2*U.card)) + xs.length * (2*U.card + cs.1.length)
  ((((labels.1,good),accesses + cs.2),a.1.2+b.2),a.2+w.2+labels.2)

theorem indexedPartition_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (points : List (Fin n)) (T : Finset (Fin n)) (m k Z r L p q : ℕ)
    (hr : r ≤ m ∨ r ≤ 2*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let d := (readMatrix xs read).1
    let a := indexedPartition xs (meterMatrix xs read).1 points T r L p q
    a.1 = partition xs d points T r L p q ∧
    a.2 ≤ a.1.1.2 * (room xs d m k Z)^4 := by
  intro d
  unfold d
  let U := points.toFinset
  let a := meterScan (indexedScore xs (meterMatrix xs read).1 U T L p q) (ticks r)
  let j := a.1.1.1.getD 0
  let w := indexedWindow xs (meterMatrix xs read).1 U j L
  let cs := (Ratio.order xs w.1.1 w.1.2 points.length points T).1
  obtain ⟨eq,_,u⟩ := indexedSearch_spec all nd read m k Z U T L p q r hr hl
  dsimp only [indexedSearch] at eq u
  have hj : j ≤ 4*m ∨ j ≤ 8*k := by
    unfold j a
    rw [eq]
    have := search_le xs (readMatrix xs read).1 U T L p q r
    omega
  obtain ⟨e,v⟩ := indexedWindow_spec all nd read m k Z U j L hj hl
  obtain ⟨f,t⟩ := indexedLabels_spec all read m k Z cs.1 j L hj hl
  constructor
  · unfold cs w j a U at f
    unfold j a U at e
    unfold U at eq
    simp only [indexedPartition,f]
    simp only [e]
    simp only [eq,partition]
  · apply (Nat.add_le_add (Nat.add_le_add u v) t).trans
    change _ ≤ (a.1.1.2 * (T.card * (2*U.card)) +
      xs.length * (2*U.card + cs.1.length) + cs.2) * _
    rw [Nat.add_mul]
    apply le_trans _ (Nat.le_add_right _ _)
    change a.1.1.2 * (T.card * (2*U.card)) * _ +
      xs.length * (2*U.card) * _ + xs.length * (cs.1.length * _) ≤ _
    exact le_of_eq (by ring)

def indexedLight (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n)) (L M : ℕ) :=
  meterSelect xs U (fun x =>
    let row := meterSelect xs U (fun y => probeAt get 1 L y x)
    (decide (row.1.card ≤ M),row.2))

theorem indexedLight_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (U : Finset (Fin n)) (m k Z L M : ℕ) (hl : L ≤ 32768*Z) :
    let d := (readMatrix xs read).1
    let a := indexedLight xs (meterMatrix xs read).1 U L M
    a.1 = light d U L M ∧ a.2 ≤ xs.length * xs.length * (room xs d m k Z)^4 := by
  intro d
  unfold d
  intro a
  have bound : U.card ≤ xs.length := Ratio.size_bound all U
  suffices a.1 = light (readMatrix xs read).1 U L M ∧ a.2 ≤ U.card*(U.card*(room xs (readMatrix xs read).1 m k Z)^4) by
    rw [Nat.mul_assoc]
    exact ⟨this.1,this.2.trans (Nat.mul_le_mul bound (Nat.mul_le_mul_right _ bound))⟩
  apply meterSelect_spec all nd
  intro x
  have probe (y) := probeAt_spec all read m k Z 1 L (by omega) (Or.inl hl) y x
  obtain ⟨eq,cost⟩ := meterSelect_spec all nd U
    (fun y => probeAt (meterMatrix xs read).1 1 L y x)
    (fun y => (test ((readMatrix xs read).1 x y) 1 L).1.1) ((room xs (readMatrix xs read).1 m k Z)^4)
    (fun y => ⟨iff_of_eq (congrArg (· = true) (probe y).1),(probe y).2⟩)
  exact ⟨by simp only [eq,decide_eq_true_eq],cost⟩

def indexedCover (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n)) (L k : ℕ) :
    ℕ → Finset (Fin n) → ((List (Pass (Fin n)) × ℕ) × ℕ) × ℕ
  | 0, _ => ((([],0),0),0)
  | j+1, T =>
    let p := indexedPartition xs get (enumerate xs U) T (2*k) L 1 2
    let a := indexedCover xs get U L k j (T \ p.1.1.1.2)
    (((p.1.1.1 :: a.1.1.1,p.1.1.2+a.1.1.2),p.1.2+a.1.2),p.2+a.2)

theorem indexedCover_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (U : Finset (Fin n)) (m k Z L j : ℕ) (T : Finset (Fin n))
    (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let d := (readMatrix xs read).1
    let a := indexedCover xs (meterMatrix xs read).1 U L k j T
    a.1 = cover xs d U L k j T ∧ a.2 ≤ a.1.1.2 * (room xs d m k Z)^4 := by
  intro d
  unfold d
  induction j generalizing T with
  | zero => simp [indexedCover,cover]
  | succ j ih =>
    let p := indexedPartition xs (meterMatrix xs read).1 (enumerate xs U) T (2*k) L 1 2
    obtain ⟨eq,u⟩ := indexedPartition_spec all nd read (enumerate xs U) T m k Z (2*k) L 1 2
      (Or.inr le_rfl) hl
    obtain ⟨e,v⟩ := ih (T \ p.1.1.1.2)
    unfold p at e
    dsimp only [indexedCover,cover]
    constructor
    · simp only [e]
      simp only [eq]
    · rw [Nat.add_mul]
      exact Nat.add_le_add u v

def indexedGrid (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :=
  let pts := enumerate xs S
  let p := indexedPartition xs get pts pts.toFinset m u k m
  let U := pts.toFinset \ p.1.1.1.2
  let t := indexedLight xs get U (256*u) M
  let a := indexedCover xs get U L k k t.1
  (((((p.1.1.1.1,U),a.1.1.1),p.1.1.2+a.1.1.2),p.1.2+a.1.2),p.2+t.2+a.2)

theorem indexedGrid_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (S : Finset (Fin n)) (m k Z M : ℕ) :
    let d := (readMatrix xs read).1
    let a := indexedGrid xs (meterMatrix xs read).1 S m (128*Z) (lightZ k Z) k M
    a.1 = compute xs d S m (128*Z) (lightZ k Z) k M ∧
    a.2 ≤ (a.1.1.2 + xs.length * xs.length) * (room xs d m k Z)^4 := by
  intro d
  unfold d
  let pts := enumerate xs S
  let p := indexedPartition xs (meterMatrix xs read).1 pts pts.toFinset m (128*Z) k m
  let U := pts.toFinset \ p.1.1.1.2
  let t := indexedLight xs (meterMatrix xs read).1 U (256*(128*Z)) M
  obtain ⟨eq,u⟩ := indexedPartition_spec all nd read pts pts.toFinset m k Z m (128*Z) k m
    (Or.inl le_rfl) (Or.inl (by omega))
  obtain ⟨e,v⟩ := indexedLight_spec all nd read U m k Z (256*(128*Z)) M (by omega)
  obtain ⟨f,w⟩ := indexedCover_spec all nd read U m k Z (lightZ k Z) k t.1 (Or.inr rfl)
  constructor
  · dsimp only [t,U,p,pts] at f e eq
    simp only [indexedGrid,f]
    simp only [e]
    simp only [eq,compute]
  · apply (Nat.add_le_add (Nat.add_le_add u v) w).trans
    dsimp only [indexedGrid,t,U,p,pts]
    exact le_of_eq (by ring)

def indexedJoin (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n)) (u : ℕ)
    (p : (Fin n) → Option (Fin n)) (f : (Fin n) → (Fin n)) :=
  let hit := meterSelect xs U (fun a => meterAny xs S (fun b =>
    if b ∈ U then (false,0) else
    let r := get b a
    let z := test r.1 1 (4*u)
    (z.1.2,z.2+r.2)))
  let out := labelTable xs (attach U p f (· ∈ hit.1.image f))
  ((out.1,out.2 + U.card*S.card),hit.2)

theorem indexedJoin_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (S U : Finset (Fin n)) (m k Z u : ℕ)
    (p : (Fin n) → Option (Fin n)) (f : (Fin n) → (Fin n)) (hu : 4*u ≤ 32768*Z) :
    let d := (readMatrix xs read).1
    let a := indexedJoin xs (meterMatrix xs read).1 S U u p f
    a.1 = join xs d S U u p f ∧ a.2 ≤ a.1.2 * (room xs d m k Z)^4 := by
  intro d
  unfold d
  let row := fun a => meterAny xs S (fun b =>
    if b ∈ U then (false,0) else
    let r := (meterMatrix xs read).1 b a
    let z := test r.1 1 (4*u)
    (z.1.2,z.2+r.2))
  obtain ⟨eq,v⟩ := meterSelect_spec all nd U row
    (fun a => ∃ b ∈ S, b ∉ U ∧ (test ((readMatrix xs read).1 b a) 1 (4*u)).1.2)
    (S.card*(room xs (readMatrix xs read).1 m k Z)^4) (by
      intro a
      apply meterAny_spec all nd
      intro b
      by_cases hb : b ∈ U
      · simp [hb]
      · simp only [hb,if_false,not_false_eq_true,true_and]
        obtain ⟨e,h⟩ := meterMatrix_spec xs read
        have z : ((meterMatrix xs read).1 b a).1 = (readMatrix xs read).1 b a :=
          congrArg (fun t => t.1 b a) e
        rw [z]
        exact ⟨Iff.rfl,probe_budget all (readMatrix xs read).1 m k Z b a (by omega) (Or.inl hu) (h b a)⟩)
  constructor
  · exact congrArg (fun A : Finset (Fin n) =>
      let out := labelTable xs (attach U p f (· ∈ A.image f))
      (out.1,out.2+U.card*S.card)) eq
  · apply v.trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

def indexedPack (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) : List (Fin n) → (Finset (Fin n) × ℕ) × ℕ
  | [] => ((∅,0),0)
  | x::rest =>
    let tail := indexedPack xs get u rest
    let Q := tail.1.1
    let a := meterAny xs Q (fun y =>
      probeAt get 2 (256*u) y x)
    ((if a.1 then Q else insert x Q,tail.1.2+2*Q.card),tail.2+a.2)

theorem indexedPack_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (m k Z u : ℕ) (hu : 256*u ≤ 32768*Z) (ls : List (Fin n)) :
    let d := (readMatrix xs read).1
    let a := indexedPack xs (meterMatrix xs read).1 u ls
    a.1 = packCount (near d u) ls ∧ a.2 ≤ a.1.2 * (room xs d m k Z)^4 := by
  intro d
  unfold d
  induction ls with
  | nil => simp [indexedPack,packCount]
  | cons x ls ih =>
    let Q := (indexedPack xs (meterMatrix xs read).1 u ls).1.1
    obtain ⟨e,b⟩ := meterAny_spec all nd Q
      (fun y => probeAt (meterMatrix xs read).1 2 (256*u) y x)
      (fun y => near (readMatrix xs read).1 u x y = true) ((room xs (readMatrix xs read).1 m k Z)^4)
      (fun y => by
        have h := probeAt_spec all read m k Z 2 (256*u) (by omega) (Or.inl hu) y x
        exact ⟨iff_of_eq (congrArg (· = true) h.1),h.2⟩)
    constructor
    · unfold Q at e
      simp only [indexedPack,e]
      simp only [ih.1,packCount]
    · dsimp only [indexedPack]
      rw [Nat.add_mul]
      exact Nat.add_le_add ih.2 (b.trans (Nat.mul_le_mul_right _ (by unfold Q; omega)))

def indexedBranch (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S Q : Finset (Fin n)) (next : Resume (Fin n)) :=
  if 1 < Q.card then
    let qs := enumerate xs Q
    let ps := qs.product qs
    let sorted := meterSort (edgeProbe get) ps.length ps
    let out := sweep xs sorted.1.1 ∅ id
    ((next S qs out.1,sorted.1.2 + out.2),sorted.2)
  else (((rep xs (fun _ => ()),0),0),0)

theorem indexedBranch_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (read : Query (Fin n)) (m k Z : ℕ) (S Q : Finset (Fin n)) (next : Resume (Fin n)) :
    let d := (readMatrix xs read).1
    let a := indexedBranch xs (meterMatrix xs read).1 S Q next
    a.1 = branch xs S Q (treeChild xs d next) ∧ a.2 ≤ a.1.2*(room xs d m k Z)^4 := by
  intro d
  unfold d
  dsimp only [indexedBranch,branch,treeChild]
  split
  · obtain ⟨eq,_,u⟩ := indexedTree_spec all read m k Z (enumerate xs Q)
    exact ⟨congrArg (fun t => (next S (enumerate xs Q) t.1,t.2)) eq,u⟩
  · exact ⟨rfl,Nat.zero_le _⟩

def indexedLayer (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) (next : Resume (Fin n)) (fee : ℕ → ℕ → ℕ) :=
  let grid := indexedGrid xs get S m u L k M
  let prepared := grid.1.1
  let out := prepared.1.1
  let U := out.2
  let ps := prepared.1.2
  let tab := runJobs xs U ps child
  let H := U.filter (fun v => tab.1 v = blank ps)
  let pack := indexedPack xs get u (enumerate xs H)
  let b := indexedBranch xs get H pack.1.1 next
  let f := labelTable xs (splitKey tab.1 (blank ps) b.1.1.1)
  let joined := indexedJoin xs get S U u out.1 f.1
  let g := prepared.2 + (tab.2.2 + pack.1.2 + b.1.2 + f.2 + joined.1.2)
  ((joined.1.1,fee g grid.1.2 + tab.2.1 + b.1.1.2),g,grid.2+pack.2+b.2+joined.2)

theorem indexedLayer_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (S : Finset (Fin n)) (m k Z M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) (next : Resume (Fin n)) (fee : ℕ → ℕ → ℕ) :
    let d := (readMatrix xs read).1
    let a := indexedLayer xs (meterMatrix xs read).1 S m (128*Z) (lightZ k Z) k M child next fee
    a.1 = radialLayer xs d S m (128*Z) (lightZ k Z) k M child (treeChild xs d next) fee ∧
    a.2.2 ≤ (a.2.1 + xs.length*xs.length) * (room xs d m k Z)^4 := by
  intro d
  unfold d
  let grid := indexedGrid xs (meterMatrix xs read).1 S m (128*Z) (lightZ k Z) k M
  let out := grid.1.1.1.1
  let ps := grid.1.1.1.2
  let tab := runJobs xs out.2 ps child
  let H := out.2.filter (fun v => tab.1 v = blank ps)
  let pack := indexedPack xs (meterMatrix xs read).1 (128*Z) (enumerate xs H)
  let b := indexedBranch xs (meterMatrix xs read).1 H pack.1.1 next
  let f := labelTable xs (splitKey tab.1 (blank ps) b.1.1.1)
  obtain ⟨eg,g⟩ := indexedGrid_spec all nd read S m k Z M
  obtain ⟨ep,p⟩ := indexedPack_spec all nd read m k Z (128*Z) (by omega) (enumerate xs H)
  obtain ⟨eb,v⟩ := indexedBranch_spec all read m k Z H pack.1.1 next
  obtain ⟨ej,j⟩ := indexedJoin_spec all nd read S out.2 m k Z (128*Z) out.1 f.1 (by omega)
  constructor
  · dsimp only [f,b,pack,H,tab,out,ps,grid] at ej eb ep
    simp only [indexedLayer,ej]
    simp only [eb]
    simp only [ep]
    simp only [eg,radialLayer]
  · exact layer_bill tab.2.2 f.2 g p v j

theorem indexed_reserve {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (read : Query (Fin n)) (S : Finset (Fin n)) (K Z k M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) (next : Resume (Fin n)) (fee : ℕ → ℕ → ℕ)
    (hk : K ≤ xs.length+Z) :
    let d := (readMatrix xs read).1
    let m := (count K Z).1
    let p := (scaleWord k Z).1
    let a := indexedLayer xs (meterMatrix xs read).1 S m p.1 p.2.1 k M child next fee
    a.1 = radialLayer xs d S m p.1 p.2.1 k M child (treeChild xs d next) fee ∧
    windowBill xs d S K Z k M + a.2.2 ≤ reserve xs.length a.2.1 (room xs d m k Z) := by
  intro d
  unfold d
  simp only [scaleWord_eq]
  obtain ⟨eq,u⟩ := indexedLayer_spec all nd read S (count K Z).1 k Z M child next fee
  exact ⟨eq,Nat.add_le_add (windowBill_le xs (readMatrix xs read).1 S K Z k M hk) u⟩

#print axioms indexedWindow_spec
#print axioms indexedPartition_spec
#print axioms indexedLight_spec
#print axioms indexedCover_spec
#print axioms indexedGrid_spec
#print axioms indexedJoin_spec
#print axioms indexedPack_spec
#print axioms indexedBranch_spec
#print axioms indexedLayer_spec
#print axioms indexed_reserve
end CorrelationClustering.Astra.Exec.Bits.Radial
