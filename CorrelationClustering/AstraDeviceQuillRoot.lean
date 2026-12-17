import CorrelationClustering.AstraDeviceFlareRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History UnitBox

abbrev Quill := ℕ × ℕ × ℕ

def quillRow (n i : ℕ) (p : List ℕ) : Quill :=
  (frontNumber n i p,frontNumber n (i-1) p,p.length)

def quillRows (n i : ℕ) := (frontPaths n i).map (quillRow n i)

def quillEdges (n : ℕ) := (List.range n).product (List.range n)

def quillRise (n i : ℕ) (e : ℕ × ℕ) (q : Quill) : Quill :=
  (vineId e * fernWidth n i + q.1 + 1,
   vineId e * fernWidth n (i-1) + q.2.1 + 1,q.2.2+1)

theorem quill_step (n i : ℕ) :
    quillRows n (i+1) = (0,0,0) :: (quillEdges n).flatMap fun e =>
      (quillRows n i).map (quillRise n i e) := by
  have eq : frontPaths n (i+1) = [] :: (quillEdges n).flatMap fun e =>
      (frontPaths n i).map (fernId n e :: ·) := by
    simp only [frontPaths,quillEdges,List.product,List.flatMap_assoc,List.flatMap_map,
      Function.comp_def]
  rw [quillRows,eq,List.map_cons,List.map_flatMap]
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro e he
  have h := List.mem_product.mp he
  have k := vine_id n e ⟨List.mem_range.mp h.1,List.mem_range.mp h.2⟩
  simp only [quillRows,List.map_map,Function.comp_def,quillRow,quillRise,
    frontNumber,List.length_cons,Nat.add_sub_cancel,k]

theorem quill_key (n : ℕ) (e : ℕ × ℕ) (h : e ∈ quillEdges n) :
    vineId e < n*n := by
  have he := List.mem_product.mp h
  have m : s(e.1,e.2) ∈ fernPairs n := List.mem_dedup.mpr (List.mem_map.mpr ⟨e,h,rfl⟩)
  have l : fernId n e < (fernPairs n).length := List.idxOf_lt_length_iff.mpr m
  rw [vine_id n e ⟨List.mem_range.mp he.1,List.mem_range.mp he.2⟩,vine_pairs,vine_length] at l
  exact l.trans_le (flare_square n)

theorem quill_count (n i : ℕ) :
    (quillRows n (i+1)).length = n*n*(quillRows n i).length + 1 := by
  have aux (es : List (ℕ × ℕ)) :
      (es.flatMap fun e => (quillRows n i).map (quillRise n i e)).length =
        es.length * (quillRows n i).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  have len : (quillEdges n).length = n*n := by
    refine (List.length_product _ _).trans ?_
    rw [List.length_range]
  rw [quill_step,List.length_cons,aux,len]

def quillLimit (n i : ℕ) := (n+524288)^(2*i)

theorem quill_grow (n i : ℕ) :
    n*n*quillLimit n i + quillLimit n i + 1 ≤ quillLimit n (i+1) := by
  have one : 1 ≤ quillLimit n i := Nat.one_le_pow _ _ (by omega)
  have eq : quillLimit n (i+1) = (n+524288)^2 * quillLimit n i := by
    rw [quillLimit,quillLimit,Nat.mul_succ,pow_add,Nat.mul_comm]
  rw [eq]
  calc
    _ ≤ (n*n+2)*quillLimit n i := by rw [Nat.add_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

theorem quill_bound (n i : ℕ) :
    (quillRows n i).length ≤ quillLimit n i ∧
    ∀ q ∈ quillRows n i, q.1 ≤ quillLimit n i ∧ q.2.1 ≤ quillLimit n i ∧
      q.2.2 ≤ quillLimit n i := by
  induction i with
  | zero => simp [quillRows,frontPaths,quillRow,frontNumber,quillLimit]
  | succ i ih =>
    have cap := quill_grow n i
    constructor
    · rw [quill_count]
      have h := Nat.mul_le_mul_left (n*n) ih.1
      omega
    intro q hq
    rw [quill_step,List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp
    obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨u,v,w⟩ := ih.2 p hp
    have le : fernWidth n (i-1) ≤ quillLimit n i :=
      (flare_width n (i-1)).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have l := Nat.mul_le_mul (quill_key n e he).le (flare_width n i)
    have r := Nat.mul_le_mul (quill_key n e he).le le
    change vineId e * fernWidth n i ≤ n*n*quillLimit n i at l
    simp only [quillRise]
    omega

theorem quill_cap (n r i : ℕ) (hi : i ≤ r) :
    quillLimit n i * (2*(6*quillLimit n i+2)+2) ≤ clockCap n r := by
  have one : 1 ≤ quillLimit n i := Nat.one_le_pow _ _ (by omega)
  have e : (quillLimit n i)^2 ≤ ((n+524288)^clockStages r)^14 := by
    rw [quillLimit,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by unfold clockStages; omega)
  rw [clockCap]
  refine le_trans ?_ (Nat.mul_le_mul_left 678 e)
  nlinarith [Nat.le_mul_self (quillLimit n i)]

noncomputable def quillPrice (p : Polynomial ℕ) := Polynomial.X * p.comp (6 * Polynomial.X)

theorem quill_charge (p : Polynomial ℕ) (n r : ℕ) :
    (r+1) * p.eval (6 * clockCap n r) ≤ (quillPrice p).eval (clockCap n r) := by
  rw [quillPrice,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_comp,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  exact Nat.mul_le_mul_right _ (flare_cap n r r le_rfl).2

end CorrelationClustering.Astra.Exec.Bits.Radial.Device
