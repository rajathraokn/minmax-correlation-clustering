import CorrelationClustering.AstraBoxFrontGraph
import CorrelationClustering.AstraDeviceFernRoot

namespace CorrelationClustering.Astra.UnitBox

open LP Exec.Bits.Radial.Device
variable {n : ℕ}

def frontCell (n j a b x y : ℕ) :=
  j*(n*(n*(n*n))) + (a*(n*(n*n))+(b*(n*n)+(x*n+y)))

theorem front_address (r : ℕ) (h : History (Fin n)) (short : h.length ≤ r) (a b x y : Fin n) :
    colAddress (List.finRange n) r (h,a,b,x,y) =
      frontCell n (frondRank r h) a.val b.val x.val y.val := by
  let vs := List.finRange n
  let hs := (words vs r).dedup
  let c : Col (Fin n) := (h,a,b,x,y)
  let j := frontCell n (frondRank r h) a.val b.val x.val y.val
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have ok : c ∈ (columns vs r).toFinset := List.mem_toFinset.mpr ((columns_spec all r c).mpr short)
  have he : h ∈ hs := List.mem_dedup.mpr ((words_spec all r h).mpr short)
  have hh : hs[frondRank r h]? = some h := by
    exact List.getElem?_idxOf he
  have g : ((Exec.boxCols vs r).map Subtype.val)[j]? = some c := by
    have lookup (z : Fin n) : (List.finRange n)[z.val]? = some z := by simp
    have quad := offset_product (lookup a)
      (offset_product (lookup b) (offset_product (lookup x) (lookup y)))
    simp only [List.length_product,List.length_finRange] at quad
    have e := offset_product hh quad
    simp only [List.length_product,List.length_finRange] at e
    rw [frond_blocks]
    exact e
  obtain ⟨b,hb⟩ := List.getElem?_eq_some_iff.mp g
  rw [List.length_map] at b
  rw [List.getElem_map] at hb
  have eq : (Exec.boxCols vs r)[j] = (⟨c,ok⟩ : Face.Vars vs r) := Subtype.ext hb
  change UnitBox.colAddress vs r c = j
  rw [UnitBox.colAddress,dif_pos ok,← eq]
  exact List.idxOf_getElem (List.nodup_dedup _) _ _

theorem front_rank (r : ℕ) (h : History (Fin n)) (short : h.length < r) (a b : Fin n) :
    frondRank r (s(a,b)::h) =
      fernId n (a.val,b.val) * fernWidth n (r-1) + frondRank (r-1) h + 1 := by
  cases r with
  | zero => omega
  | succ r =>
    let vs := List.finRange n
    let hs := (words vs (r+1)).dedup
    let k := fernId n (a.val,b.val) * fernWidth n r + frondRank r h + 1
    have mem : h ∈ (words vs r).dedup :=
      List.mem_dedup.mpr ((words_spec (fun i => List.mem_finRange i) r h).mpr (by omega))
    have hit : (words vs r).dedup[frondRank r h]? = some h := List.getElem?_idxOf mem
    have e := offset_product (fern_head a b) hit
    unfold vs at e
    rw [fern_width] at e
    have g : hs[k]? = some (s(a,b)::h) := by
      unfold hs vs k
      rw [fern_words,List.getElem?_cons_succ,List.getElem?_map,e]
      rfl
    obtain ⟨le,eq⟩ := List.getElem?_eq_some_iff.mp g
    change @List.idxOf _ instBEqOfDecidableEq (s(a,b)::h) hs = k
    rw [← eq]
    exact List.idxOf_getElem (List.nodup_dedup _) _ _

def frontGeometry (n j a b x y : ℕ) : List SparseRow :=
  let d := frontCell n j
  let c := d a b x y
  [([(-1,c)],0),([(1,c),(-1,d x y a b)],0),([(1,c),(-1,d b a x y)],0),
    ([(1,d a a x y)],0),([(1,c),(-1,d a b a b)],0)] ++
    (List.range n).map fun z => ([(1,c),(-1,d a z x y),(-1,d z b x y)],0)

theorem front_geometry (r : ℕ) (h : History (Fin n)) (short : h.length ≤ r) (a b x y : Fin n) :
    let vs := List.finRange n
    frontGeometry n (frondRank r h) a.val b.val x.val y.val =
      (geometry vs h a b x y).map (sparseRow vs r) := by
  intro vs
  simp only [frontGeometry,geometry,← List.map_coe_finRange,List.map_append,List.map_cons,
    List.map_nil,List.map_map,Function.comp_def,sparseRow,vs,front_address r h short]

def frontAdvance (n j child B a b x y : ℕ) (adj : List ℕ) : List SparseRow :=
  let d := frontCell n j
  let c := frontCell n child x y x y
  [([(1,c),(-1,d x y a b)],0),([(1,d x y a b),(-1,c)],0),
    ((-(B:ℤ),d a b a b) :: adj.map (fun v => (1,d x v a b)),0)]

theorem front_advance (pos neg : Fin n → Finset (Fin n)) (r B : ℕ)
    (h : History (Fin n)) (short : h.length < r) (a b x y : Fin n) :
    let vs := List.finRange n
    let child := fernId n (a.val,b.val) * fernWidth n (r-1) + frondRank (r-1) h + 1
    frontAdvance n (frondRank r h) child B a.val b.val x.val y.val
      ((frontGraph pos neg)[x.val]?.getD ([],[])).1 =
      (advance vs pos B h a b x y).map (sparseRow vs r) := by
  intro vs child
  have hit : (frontGraph pos neg)[x.val]? = some (frontAdj pos neg x) := by
    simp [frontGraph,List.getElem?_map]
  have next : (s(a,b)::h).length ≤ r := by simpa using short
  simp only [frontAdvance,advance,hit,Option.getD_some,frontAdj,List.map_cons,List.map_nil,
    List.map_map,Function.comp_def,sparseRow,vs,front_address r h short.le,
    front_address r _ next,front_rank r h short,child]

def frontQuad (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → List SparseRow) :=
  let vs := List.range n
  vs.flatMap fun a => vs.flatMap fun b => vs.flatMap fun x => vs.flatMap (f a b x)

theorem front_quad (r : ℕ) (f : ℕ → ℕ → ℕ → ℕ → List SparseRow)
    (g : Fin n → Fin n → Fin n → Fin n → List (LP.Row (Fin n)))
    (eq : ∀ a b x y : Fin n, f a.val b.val x.val y.val =
      (g a b x y).map (sparseRow (List.finRange n) r)) :
    frontQuad n f = (quad (List.finRange n) g).map (sparseRow (List.finRange n) r) := by
  simp only [frontQuad,quad,← List.map_coe_finRange,List.flatMap_map,List.map_flatMap,
    Function.comp_def,eq]

def frontLayer (as : List FrontRow) (n r B j prev depth : ℕ) :=
  frontQuad n (frontGeometry n j) ++
    if depth < r then frontQuad n fun a b x y =>
      frontAdvance n j (fernId n (a,b) * fernWidth n (r-1) + prev + 1) B a b x y
        (as[x]?.getD ([],[])).1
    else []

theorem front_rest (pos neg : Fin n → Finset (Fin n)) (r B : ℕ) :
    let vs := List.finRange n
    frontRest pos r B = (words vs r).flatMap fun h =>
      frontLayer (frontGraph pos neg) n r B (frondRank r h) (frondRank (r-1) h) h.length := by
  intro vs
  rw [frontRest,List.map_flatMap]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro h hm
  have short := (words_spec (fun i => List.mem_finRange i) r h).mp hm
  rw [List.map_append,frontLayer,front_quad r _ _ (front_geometry r h short)]
  by_cases lt : h.length < r
  · rw [if_pos lt,if_pos lt,front_quad r _ _ (front_advance pos neg r B h lt)]
  · rw [if_neg lt,if_neg lt,List.map_nil]

def frontCode (h : History (Fin n)) : List ℕ :=
  h.map fun e => @List.idxOf _ instBEqOfDecidableEq (Sym2.map Fin.val e) (fernPairs n)

def frontPaths (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | r+1 => [] :: (List.range n).flatMap fun a => (List.range n).flatMap fun b =>
      (frontPaths n r).map (fernId n (a,b) :: ·)

theorem front_paths (n r : ℕ) :
    frontPaths n r = (words (List.finRange n) r).map frontCode := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [frontPaths,ih,words,← List.map_coe_finRange]
    simp only [List.flatMap_map,List.map_cons,List.map_flatMap,List.map_map,Function.comp_def]
    rfl

def frontNumber (n : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | r, a::hs => a * fernWidth n (r-1) + frontNumber n (r-1) hs + 1

theorem front_number (r : ℕ) (h : History (Fin n)) (short : h.length ≤ r) :
    frontNumber n r (frontCode h) = frondRank r h := by
  induction h generalizing r with
  | nil =>
    obtain ⟨ts,eq,ne⟩ := offset_empty (List.finRange n) r
    rw [frondRank,eq,List.dedup_cons_of_notMem ne]
    rfl
  | cons p h ih =>
    induction p using Sym2.ind with
    | h a b =>
      have lt : h.length < r := short
      rw [front_rank r h lt a b]
      change frontNumber n r (fernId n (a.val,b.val) :: frontCode h) = _
      rw [frontNumber,ih (r-1) (by omega)]

def frontRemainder (as : List FrontRow) (n r B : ℕ) :=
  (frontPaths n r).flatMap fun p =>
    frontLayer as n r B (frontNumber n r p) (frontNumber n (r-1) p) p.length

theorem front_remainder (pos neg : Fin n → Finset (Fin n)) (r B : ℕ) :
    frontRemainder (frontGraph pos neg) n r B = frontRest pos r B := by
  rw [frontRemainder,front_paths,List.flatMap_map,front_rest pos neg]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro h hm
  have short := (words_spec (fun i => List.mem_finRange i) r h).mp hm
  have len : (frontCode h).length = h.length := by simp [frontCode]
  rw [front_number r h short,len]
  by_cases lt : h.length < r
  · rw [front_number (r-1) h (by omega)]
  · simp only [frontLayer,if_neg lt]

def frontData (as : List FrontRow) (r B : ℕ) :=
  let n := as.length
  (fernWidth n r * (n*(n*(n*n))),frontRows as B ++ frontRemainder as n r B)

theorem front_data (pos neg : Fin n → Finset (Fin n)) (r B : ℕ)
    (hb : B ≤ (List.finRange n).length) :
    let t := sparseTrial (fun i => List.mem_finRange i) (List.nodup_finRange n) pos neg r B hb
    frontData (frontGraph pos neg) r B = (t.key.plan.base.cols,t.rows) := by
  intro t
  apply Prod.ext
  · change fernWidth (frontGraph pos neg).length r * _ = (Exec.boxCols (List.finRange n) r).length
    rw [(front_size pos neg).1,fern_dimension]
  · change frontRows (frontGraph pos neg) B ++
      frontRemainder (frontGraph pos neg) (frontGraph pos neg).length r B = t.rows
    rw [(front_size pos neg).1,front_remainder pos neg,front_trial pos neg r B hb]
#print axioms front_address
#print axioms front_rank
#print axioms front_geometry
#print axioms front_advance
#print axioms front_quad
#print axioms front_rest
#print axioms front_paths
#print axioms front_number
#print axioms front_remainder
#print axioms front_data
end CorrelationClustering.Astra.UnitBox
