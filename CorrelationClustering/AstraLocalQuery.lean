import CorrelationClustering.AstraLocalScalar

namespace CorrelationClustering.Astra.Exec
open Bits.Radial
variable {V : Type*}

def minCell (x y : ℚ) := if (leRat x y).1.1 then x else y

theorem minCell_eq (x y : ℚ) : minCell x y = min x y := by
  simp [minCell,leRat_eq,min_def]

def readMarginal (d : V → V → ℚ) : Sym2 V → ℚ :=
  Sym2.lift ⟨fun a b => minCell (d a b) (d b a),fun _ _ => by simp only [minCell_eq,min_comm]⟩

theorem readMarginal_eq (d : V → V → ℚ) (p : Sym2 V) :
    readMarginal d p = marginal d p := by
  exact Sym2.inductionOn p (fun _ _ => minCell_eq _ _)

def edgeList [DecidableEq V] (xs : List V) (F : Finset (Sym2 V)) :=
  ((xs.product xs).map fun p => s(p.1,p.2)).dedup.filter (· ∈ F)

theorem edgeList_eq [DecidableEq V] {xs : List V} (all : ∀ i, i ∈ xs) (F : Finset (Sym2 V)) :
    (edgeList xs F).toFinset = F := by
  ext p
  refine Sym2.inductionOn p (fun a b => ?_)
  have mem : s(a,b) ∈ (xs.product xs).map (fun p => s(p.1,p.2)) :=
    List.mem_map.mpr ⟨(a,b),by simp [all],rfl⟩
  simp only [edgeList,List.mem_toFinset,List.mem_filter,List.mem_dedup,mem,true_and,
    decide_eq_true_eq]

def edgeFold (d : V → V → ℚ) (get : Sym2 V → ℚ × ℕ) : List (Sym2 V) → ℚ × ℕ
  | [] => (0,0)
  | p :: ps =>
    let z := get p
    let t := field true z.1 (readMarginal d p)
    let rest := edgeFold d get ps
    ((field false t.1 rest.1).1,z.2+5+rest.2)

theorem edgeFold_eq (d : V → V → ℚ) (get : Sym2 V → ℚ × ℕ) (ps : List (Sym2 V)) :
    edgeFold d get ps =
    (ps.map fun p => ((get p).1 / marginal d p,(get p).2+5)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [edgeFold,ih,field_eq,readMarginal_eq,List.map_cons,List.sum_cons]
    rfl

variable [DecidableEq V]

def localQuery (xs : List V) (read : Query V) (d : V → V → ℚ) (F : Finset (Sym2 V)) (K : ℕ) :
    Query V :=
  let ps := edgeList xs F
  fun ⟨h,a,b,c,e⟩ =>
    let base := read (h,a,b,c,e)
    let extra := edgeFold d (fun p => read (h ++ [p],a,b,c,e)) ps
    let total := field false base.1 extra.1
    ((field true total.1 K).1,base.2+extra.2+1)

theorem localQuery_eq {xs : List V} (all : ∀ i, i ∈ xs)
    (read : Query V) (d : V → V → ℚ) (F : Finset (Sym2 V)) (K : ℕ) :
    localQuery xs read d F K = queryStep read d F K := by
  funext c
  obtain ⟨h,a,b,x,y⟩ := c
  have clean : (edgeList xs F).Nodup := List.Nodup.filter _ (List.nodup_dedup _)
  simp only [localQuery,queryStep,field_eq,edgeFold_eq,← List.sum_toFinset _ clean,edgeList_eq all]
  rfl

#print axioms localQuery_eq
end CorrelationClustering.Astra.Exec
