import CorrelationClustering.AstraDeviceLimbNode

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem twig_cache (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let vs := List.finRange n
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    (retainCache (List.nodup_finRange n) grid.1.2 grid.2 f).1 =
      codes grid.1.2 (fun P => (retainView (f P)).1) (grid.2.map viewPass) := by
  intro vs grid
  let U := grid.1.2
  let ps := grid.2.map viewPass
  let g := fun P => (retainView (f P)).1
  let child := fun P => (g P,0)
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have nd := List.nodup_finRange n
  refine (retainCache_spec all nd get S m u L k M (f := f) (g := child) (fun _ => rfl)).1.trans ?_
  let sets := requests vs U ps
  have len : sets.length ≤ vs.length :=
    (List.dedup_sublist _).length_le.trans (retainJobs_spec all nd get S m u L k M).2.2.1
  let tab := sets.map (fun P => (P,child P))
  let read := fun P => ((lookupCount (id,0) P tab).1.1,(lookupCount (id,0) P tab).2)
  have h (P) : (read P).2 ≤ vs.length :=
    (lookupCount_spec (id,0) P tab).2.trans (by simpa only [tab,List.length_map] using len)
  change (runJobs vs U ps child).1 = codes U g ps
  simp only [runJobs,(distinct_spec (jobs vs U ps)).1]
  refine (codeTable_spec all U ps read h).1.trans (codes_ext all U ps ?_)
  intro P hp
  have a := (batch_spec sets child g 0 (fun _ => ⟨rfl,le_rfl⟩)).1 P hp
  exact (congrArg Prod.fst (lookupCount_spec (id,0) P tab).1).trans a

theorem twig_mark (U : Finset (Fin n)) (g : Finset (Fin n) → Fin n → Fin n)
    (p : Pass (Fin n)) (v : Fin n) (hv : v ∈ U) :
    mark U g p v ≠ none ↔ ∃ c ∈ p.2,
      let P := U.filter fun w => p.1 w = p.1 c
      v ∈ P ∧ g P c = g P v := by
  let f := fun i => if ∃ c ∈ p.2, p.1 c = i then g (U.filter fun w => p.1 w = i) else id
  have e : mark U g p v ≠ none ↔
      ∃ c ∈ p.2, p.1 c = p.1 v ∧ f (p.1 c) c = f (p.1 v) v := by
    change retain p.2 p.1 f v ≠ none ↔ _
    simp [retain]
  rw [e]
  constructor
  · rintro ⟨c,hc,eq,h⟩
    refine ⟨c,hc,Finset.mem_filter.mpr ⟨hv,eq.symm⟩,?_⟩
    rw [← eq] at h
    simpa only [f,if_pos (show ∃ a ∈ p.2, p.1 a = p.1 c from ⟨c,hc,rfl⟩)] using h
  · rintro ⟨c,hc,hv',h⟩
    have eq := (Finset.mem_filter.mp hv').2
    refine ⟨c,hc,eq.symm,?_⟩
    rw [eq]
    simpa only [f,if_pos (show ∃ a ∈ p.2, p.1 a = p.1 c from ⟨c,hc,rfl⟩)] using h

abbrev TwigData := List (Tape × List ℕ)

def twigRead (P : Tape) : TwigData → List ℕ
  | [] => []
  | (bs,ys)::xs => if P = bs then ys else twigRead P xs

def twigRows (ps : List (Finset (Fin n))) (g : Finset (Fin n) → Fin n → Fin n) : TwigData :=
  ps.map fun P => (packedMask P,(List.finRange n).map fun v => (g P v).val)

theorem twig_read (P : Finset (Fin n)) (ps : List (Finset (Fin n)))
    (g : Finset (Fin n) → Fin n → Fin n) (hp : P ∈ ps) (v : Fin n) :
    (twigRead (packedMask P) (twigRows ps g))[v.val]? = some (g P v).val := by
  induction ps with
  | nil => simp at hp
  | cons Q ps ih =>
    rw [twigRows,List.map_cons,twigRead]
    by_cases h : P = Q
    · subst Q
      simp [List.getElem?_map]
    · rw [if_neg (mt (packedMask_eq P Q).mp h)]
      exact ih ((List.mem_cons.mp hp).resolve_left h)

def twigTags (U : Finset (Fin n)) (ps : List (Pass (Fin n))) :=
  ps.flatMap fun p => (enumerate (List.finRange n) p.2).map fun c =>
    (c.val,packedMask (U.filter fun w => p.1 w = p.1 c))

def twigHit (rows : TwigData) (x : ℕ) (tag : ℕ × Tape) :=
  let ys := twigRead tag.2 rows
  tag.2[x]?.getD false && decide (ys[tag.1]? = ys[x]?)

theorem twig_hit (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (g : Finset (Fin n) → Fin n → Fin n) (v : Fin n) (hv : v ∈ U) :
    let rows := twigRows (requests (List.finRange n) U ps) g
    (twigTags U ps).any (twigHit rows v.val) = true ↔ ∃ p ∈ ps, mark U g p v ≠ none := by
  intro rows
  have eq (p : Pass (Fin n)) (hp : p ∈ ps) (c : Fin n) (hc : c ∈ p.2) :
      let P := U.filter fun w => p.1 w = p.1 c
      twigHit rows v.val (c.val,packedMask P) = true ↔ v ∈ P ∧ g P c = g P v := by
    intro P
    have mem : P ∈ requests (List.finRange n) U ps := by
      rw [requests,List.mem_dedup,jobs]
      exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨c,by simp [enumerate,hc],rfl⟩⟩
    have bit : (packedMask P)[v.val]?.getD false = maskBit P v := by
      simp [packedMask,List.getElem?_map]
    simp only [twigHit,rows,bit,twig_read P _ g mem,Bool.and_eq_true,maskBit_iff,
      decide_eq_true_eq,Option.some.injEq,Fin.val_inj]
  simp only [List.any_eq_true,twigTags,List.mem_flatMap,List.mem_map,enumerate,List.mem_filter,
    List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨p,hp,c,hc,rfl⟩,h⟩
    exact ⟨p,hp,(twig_mark U g p v hv).mpr ⟨c,hc,(eq p hp c hc).mp h⟩⟩
  · rintro ⟨p,hp,h⟩
    obtain ⟨c,hc,h⟩ := (twig_mark U g p v hv).mp h
    exact ⟨_,⟨p,hp,c,hc,rfl⟩,(eq p hp c hc).mpr h⟩

def twigMask (bs : Tape) (tags : List (ℕ × Tape)) (rows : TwigData) :=
  (List.range bs.length).map fun x => bs[x]?.getD false && !(tags.any (twigHit rows x))

theorem twig_mask (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (g : Finset (Fin n) → Fin n → Fin n) :
    let vs := List.finRange n
    twigMask (packedMask U) (twigTags U ps) (twigRows (requests vs U ps) g) =
      packedMask (heavyScan vs U (codes U g ps) (blank ps)).1 := by
  intro vs
  have len : (packedMask U).length = n := by simp [packedMask]
  rw [(heavyScan_spec (fun i => List.mem_finRange i) U _ _).1,twigMask,len,
    ← List.map_coe_finRange,List.map_map]
  conv => rhs; unfold packedMask
  apply List.map_congr_left
  intro v _
  have bit : (packedMask U)[v.val]?.getD false = maskBit U v := by
    simp [packedMask,List.getElem?_map]
  have e : codes U g ps v = blank ps ↔ ∀ p ∈ ps, mark U g p v = none := by
    rw [codes,blank,List.map_inj_left]
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def,bit,Bool.and_eq_true,maskBit_iff,Finset.mem_filter,e,
    Bool.not_eq_true',← Bool.not_eq_true]
  by_cases hv : v ∈ U
  · simp [hv,twig_hit U ps g v hv,vs]
  · simp [hv]

#print axioms twig_cache
#print axioms twig_mark
#print axioms twig_read
#print axioms twig_hit
#print axioms twig_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
