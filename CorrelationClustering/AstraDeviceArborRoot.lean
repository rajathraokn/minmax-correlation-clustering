import CorrelationClustering.AstraDeviceSapRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev ArborOp (n : ℕ) := Option (Option (Finset (Fin n) × ℕ × ℕ))

/-- The script stores a return, a copy, or a mask and two parameters.
There are no query tables in the instructions. -/
inductive Arbor : Query (Fin n) → List (Sap n) → List (ArborOp n) → Prop
  | empty (w) : Arbor w [] []
  | node (a : Sap n) {ts es} : Arbor a.dst ts es →
      Arbor a.src (a::ts) (some a.via :: (es ++ [none]))
  | join {w xs ys us vs} : Arbor w xs us → Arbor w ys vs → Arbor w (xs ++ ys) (us ++ vs)

theorem arbor_join {α : Type} (w : Query (Fin n)) (ls : List α)
    (f : α → List (Sap n)) (g : α → List (ArborOp n)) (h : ∀ a, Arbor w (f a) (g a)) :
    Arbor w (ls.map f).flatten (ls.map g).flatten := by
  induction ls with
  | nil => exact .empty w
  | cons a ls ih =>
    rw [List.map_cons,List.map_cons,List.flatten_cons,List.flatten_cons]
    exact .join (h a) ih

theorem arbor_size {w : Query (Fin n)} {ts es} (h : Arbor w ts es) :
    es.length = 2*ts.length := by
  induction h with
  | empty => rfl
  | node a _ ih => simp only [List.length_cons,List.length_append,List.length_nil]; omega
  | join _ _ ih ig => simp only [List.length_append]; omega

def arborTree (B k : ℕ) : ℕ → Finset (Fin n) → ℕ → ℕ → Sap n → List (ArborOp n)
  | 0, _, _, _, a => [some a.via,none]
  | s+1, S, K, Z, a =>
    let w := a.dst
    let xs := List.finRange n
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let M := (thresholdWord B Z s).1
    let child := fun P => indexedExecute xs B k s P p.2.1 p.2.1 w
    let h := layerHeavy xs get S m p.1 p.2.1 k M child
    let tree := layerTree xs get h.2
    some a.via :: ( (((layerSets xs get S m p.1 p.2.1 k M).map
      (fun P => arborTree B k s P p.2.1 p.2.1 (sapSame w))).flatten ++
      (if 1 < h.2.card then
        let l := (enumerate xs h.2).toFinset.card
        let v := (Mix.prepare xs w (fun i j => (get i j).1) tree l).1
        arborTree B k s h.1 l p.2.2 ⟨w,v,some (h.1,p.1,l)⟩
       else [])) ++ [none])

set_option maxHeartbeats 1500000 in
theorem arbor_tree (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (a : Sap n) :
    Arbor a.src (sapTree B k s S K Z a) (arborTree B k s S K Z a) := by
  induction s generalizing S K Z a with
  | zero => exact .node a (.empty _)
  | succ s ih =>
    rw [sapTree,arborTree]
    apply Arbor.node
    apply Arbor.join
    · apply arbor_join
      exact fun P => ih P _ _ (sapSame a.dst)
    · split
      · exact ih _ _ _ ⟨_,_,some (_,_,_)⟩
      · exact .empty _

def arborDispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ) (h : aligned db r) :
    Query (Fin n) × List (ArborOp n) :=
  match (searchDB db r h n le_rfl).1 with
  | none => (fun _ => (0,0),[])
  | some a =>
    if n = 0 then (fun _ => (0,0),[]) else if a.B = 0 then (fun _ => (0,0),[]) else
    (a.read,arborTree a.B (startWord n r).1.1 r (rootSet n) 1 (startWord n r).1.2 (sapSame a.read))

def arborRun (G : SignedGraph (Fin n)) (r : ℕ) :=
  @arborDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)

theorem arbor_run (G : SignedGraph (Fin n)) (r : ℕ) :
    let a := arborRun G r
    Arbor a.1 (sapRun G r) a.2 ∧ Canopy r (canopyBits n r) a.1 := by
  suffices ∀ [DecidableEq (Fin n)] (db : List (Read.Block n)) (h : aligned db r),
      let a := arborDispatch db r h
      Arbor a.1 (sapDispatch db r h) a.2 ∧ Canopy r (canopyBits n r) a.1 from
    @this (binaryEq n) (reload G r).1 (reload_aligned G r)
  intro inst db h a
  have pos : 0 < canopyStep n := by unfold canopyStep; positivity
  have large : 0 < canopyBits n r := by unfold canopyBits canopyBase; positivity
  have nil : Arbor (n := n) (fun _ => (0,0)) [] [] ∧
      Canopy (n := n) r (canopyBits n r) (fun _ => (0,0)) := by
    refine ⟨.empty _,fun c => ?_⟩
    simp [Width]
    exact Nat.one_le_pow _ _ (by decide)
  unfold a arborDispatch sapDispatch
  cases hit : (searchDB db r h n le_rfl).1 with
  | none => exact nil
  | some a =>
    by_cases hn : n = 0
    · simp only [if_pos hn]
      exact nil
    by_cases hz : a.B = 0
    · simp only [if_neg hn,if_pos hz]
      exact nil
    simp only [if_neg hn,if_neg hz]
    exact ⟨arbor_tree _ _ _ _ _ _ (sapSame a.read),
      canopy_mono (canopy_search db r h n le_rfl a hit).2 (Nat.le_mul_of_pos_left _ (by positivity))⟩

def ArborSpan {α : Type} (step : Tape → α → Tape) (C : ℕ) (x : Tape) (es : List α) (y : Tape) :=
  es.foldl step x = y ∧
  ∀ j : ℕ, ((es.take j).foldl step x).length ≤ x.length + es.length*C

theorem arbor_single {α : Type} {step : Tape → α → Tape} {C : ℕ} {x y : Tape} {e : α}
    (eq : step x e = y) (le : y.length ≤ x.length + C) : ArborSpan step C x [e] y := by
  refine ⟨eq,?_⟩
  intro j
  cases j <;> simp [eq,le]

theorem arbor_append {α : Type} {step : Tape → α → Tape} {C : ℕ} {x y z : Tape} {us vs : List α}
    (f : ArborSpan step C x us y) (g : ArborSpan step C y vs z) :
    ArborSpan step C x (us ++ vs) z := by
  refine ⟨by rw [List.foldl_append,f.1,g.1],?_⟩
  intro j
  rw [List.length_append,add_mul]
  by_cases le : j ≤ us.length
  · rw [List.take_append_of_le_length le]
    exact (f.2 j).trans (by omega)
  · rw [show j = us.length + (j-us.length) by omega,List.take_append,List.foldl_append,f.1]
    have h := f.2 us.length
    rw [List.take_length,f.1] at h
    exact (g.2 _).trans (by omega)

theorem arbor_fold (r C : ℕ) (step : Tape → ArborOp n → Tape)
    (val : Query (Fin n) → Tape) (state : List Tape → List Tape → Tape)
    (push : ∀ a : Sap n, SapOK r a → ∀ st out,
      ArborSpan step C (state (val a.src::st) out) [some a.via]
        (state (val a.dst::val a.src::st) (val a.dst::out)))
    (pop : ∀ v st out, ArborSpan step C (state (v::st) out) [none] (state st out))
    {w : Query (Fin n)} {ts es} (h : Arbor w ts es) (ok : ∀ a ∈ ts, SapOK r a) (st out : List Tape) :
    ArborSpan step C (state (val w::st) out) es
      (state (val w::st) ((ts.map (fun a => val a.dst)).reverse ++ out)) := by
  induction h generalizing st out with
  | empty => simp [ArborSpan]
  | node a _ ih =>
    have p := push a (ok a List.mem_cons_self) st out
    have q := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)) (val a.src::st) (val a.dst::out)
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact arbor_append p (arbor_append q (pop _ _ _))
  | join _ _ ih ig =>
    have p := ih (fun a ha => ok a (List.mem_append_left _ ha)) st out
    rw [List.map_append,List.reverse_append,List.append_assoc]
    exact arbor_append p (ig (fun a ha => ok a (List.mem_append_right _ ha)) st _)

theorem arbor_block (r : ℕ) (hn : 2 ≤ n) :
    (n^2+1)^r ≤ (fernWidth n r)^2 := by
  have g : n+1 ≤ vineSize n := by
    unfold vineSize
    have h := Nat.mul_le_mul_right (n+1) hn
    omega
  have h : n^2+1 ≤ vineSize n ^ 2 := by nlinarith
  induction r with
  | zero => simp [fernWidth]
  | succ r ih =>
    rw [pow_succ',fernWidth,vine_pairs,vine_length]
    apply (Nat.mul_le_mul h ih).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _

theorem arbor_cols (r : ℕ) (hn : 2 ≤ n) :
    Exec.cellCap n r ≤ (boxCols (List.finRange n) r).length ^ 2 := by
  have e : shootSpan n = n^4 := by unfold shootSpan; ring
  rw [Exec.cellCap,(shoot_size n r).2,mul_pow,e]
  exact Nat.mul_le_mul (arbor_block r hn) (Nat.le_self_pow (by decide) _)

def arborLimit (m : ℕ) := (16*(m^2+11)^3)^2

theorem arbor_cap (r : ℕ) (hn : 2 ≤ n) {m : ℕ}
    (len : (boxCols (List.finRange n) r).length ≤ m) :
    canopyWire n r ≤ arborLimit m := by
  let c := Exec.cellCap n r
  let h := 16*(c+11)^3
  have hc : canopyBits n r ≤ c^2*h :=
    Nat.mul_le_mul (canopy_power n r hn) (canopy_base n r)
  have l : c ≤ m^2 := (arbor_cols r hn).trans (Nat.pow_le_pow_left len 2)
  change c * (6*(canopyBits n r+1)+8) ≤ _
  calc
    _ ≤ c * (6*(c^2*h+1)+8) := by gcongr
    _ ≤ h^2 := by
      unfold h
      nlinarith [Nat.zero_le (c^3),Nat.zero_le (c^4),Nat.zero_le (c^5),Nat.zero_le (c^6)]
    _ ≤ arborLimit m := by unfold h arborLimit; gcongr

def arborBits (r : ℕ) : ArborOp n → ℕ
  | none => 0
  | some none => 2
  | some (some (_,u,l)) => 16*n + 2*u.size + 8*r + 2*l.size + 8

theorem arbor_volume (r : ℕ) {w : Query (Fin n)} {ts es} (h : Arbor w ts es) :
    (es.map (arborBits r)).sum ≤ (ts.map (sapInputSize r)).sum + ts.length := by
  induction h with
  | empty => simp
  | node a _ ih =>
    have le : arborBits r (some a.via) ≤ sapInputSize r a + 1 := by
      unfold sapInputSize
      cases a.via with
      | none => simp [arborBits]
      | some z =>
        obtain ⟨H,u,l⟩ := z
        simp only [arborBits]
        omega
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,List.length_cons]
    rw [arborBits]
    omega
  | join _ _ ih ig =>
    rw [List.map_append,List.sum_append,List.map_append,List.sum_append,List.length_append]
    omega

def arborInputSize (G : SignedGraph (Fin n)) (r : ℕ) :=
  let a := arborRun G r
  2 * sapWire r a.1 + 1 + (2*(a.2.map (arborBits r)).sum + 2*a.2.length)

theorem arbor_input (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) :
    arborInputSize G r ≤ 210 * (binaryWork G r ^ 2)^2 := by
  let W := binaryWork G r
  have pos : 1 ≤ W := by change 0 < W; unfold W binaryWork seedFee; positivity
  have aux (ts : List (Sap n)) (ok : ∀ a ∈ ts, SapOK r a) :
      (ts.map (sapInputSize r)).sum ≤ ts.length * (100 * W^2) := by
    induction ts with
    | nil => simp
    | cons a ts ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)))
        (sap_input G r hn a (ok a List.mem_cons_self))
  have g := sap_run G r
  obtain ⟨h,hw⟩ := arbor_run G r
  have root := sap_wire G r hn _ hw
  have k := arbor_size h
  have l := arbor_volume r h
  have p := (aux _ g.2).trans (Nat.mul_le_mul_right _ g.1)
  have f : W ≤ W^2 := Nat.le_self_pow (by decide) _
  have t : W^2 ≤ (W^2)^2 := Nat.le_self_pow (by decide) _
  have q : binaryWork G r * (100 * W^2) ≤ 100 * (W^2)^2 := by
    change W * _ ≤ _
    rw [mul_left_comm,sq (W^2)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ f)
  have len := g.1
  unfold arborInputSize
  unfold W at *
  dsimp only
  omega

def arborDegree (P Q : Polynomial ℕ) := max (2 * (2*P.natDegree)) (priceDegree Q)

def arborConstant (P Q : Polynomial ℕ) := P.eval 210 + canopyConstant Q

theorem arbor_work (P Q : Polynomial ℕ) (G : SignedGraph (Fin n)) {r : ℕ}
    (hn : 2 ≤ n) (hr : 4 ≤ r) :
    P.eval (arborInputSize G r) + canopyCost Q G r ≤
      arborConstant P Q * binaryWork G r ^ arborDegree P Q := by
  have pos : 0 < binaryWork G r := by unfold binaryWork seedFee; positivity
  have h := pricing_scale P (arbor_input G r hn) (by exact Nat.pow_pos pos)
  rw [← pow_mul] at h
  rw [arborConstant,add_mul]
  exact Nat.add_le_add
    (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left _ _))))
    ((canopy_work Q G hn hr).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right _ _))))

theorem arbor_rate (P Q : Polynomial ℕ) (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + P.eval (arborInputSize G r) + canopyCost Q G r : ℕ) : ℝ) ≤
      (9 + (arborConstant P Q : ℝ)) * ((n : ℝ)^(1600720/δ))^(arborDegree P Q)) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then P.eval (arborInputSize G j) + canopyCost Q G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ arborConstant P Q * (binaryWork G j)^arborDegree P Q := by
    unfold cost
    split
    · exact arbor_work P Q G hn ‹4 ≤ j›
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost (arborConstant P Q)
    (arborDegree P Q) ((Nat.le_add_right _ _).trans (le_max_right _ _)) cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  rw [Nat.add_assoc,← show cost r = P.eval (arborInputSize G r) + canopyCost Q G r from if_pos hr]
  exact steps hn

#print axioms arbor_join
#print axioms arbor_size
#print axioms arbor_tree
#print axioms arbor_run
#print axioms arbor_single
#print axioms arbor_append
#print axioms arbor_fold
#print axioms arbor_block
#print axioms arbor_cols
#print axioms arbor_cap
#print axioms arbor_volume
#print axioms arbor_input
#print axioms arbor_work
#print axioms arbor_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
