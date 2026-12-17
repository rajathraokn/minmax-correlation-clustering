import CorrelationClustering.AstraPivotBinary

namespace CorrelationClustering.Astra.Exec.Bits
open LP Matrix
variable {κ : Type*} [DecidableEq κ] {xs : List κ}

/-- Sum charges from the very same evaluations used to build the cache. -/
@[noinline] def collectWords (ks : List κ) (f : κ → Output) : (κ → Fraction) × ℕ :=
  let t := ks.map fun j => (j,f j)
  (fun j => (Elim.read j ((0,1),0) t).1,(t.map fun z => z.2.2).sum)

theorem collectWords_eq (all : ∀ j, j ∈ xs) (f : κ → Output) :
    collectWords xs f = (fun j => (f j).1,(xs.map fun j => (f j).2).sum) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · exact congrArg (fun g : κ → Output => (g j).1) (Elim.store_eq all ((0,1),0) f)
  · simp [collectWords,List.map_map,Function.comp_def]

/-- Retain the common determinant and the individual signed determinants.
The normal-equation packet needs these even when the determinant vanishes. -/
def cramerWords (ks : List κ) (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) :=
  let d := binaryDet ks w (encodeMat A)
  let t := collectWords ks fun j => binaryDet ks w (encodeMat (A.updateCol j a))
  ((d.1,t.1),d.2 + t.2)

variable [Fintype κ] {w : ℕ} {A : Elim.Mat κ} {a : κ → ℚ}

theorem det_from_trace (all : ∀ j, j ∈ xs)
    (h : Elim.During xs w xs (Elim.table xs A).1) :
    binaryDet xs w (encodeMat A) = (word A.det,(Elim.measure xs A).2 * fee w) ∧ Width w A.det := by
  rw [Elim.table_eq all] at h
  have eq : Elim.run xs xs A = A.det := Elim.run_spec all _ _ (fun j hj => (hj (all j)).elim)
  refine ⟨?_,eq ▸ (first_width h).1⟩
  simp only [binaryDet,fill_eq all,fill_size,eliminate_spec all _ _ _ h,eq,
    Elim.measure,Elim.table_eq all,Elim.table_size,add_mul]

theorem cramerWords_eq (all : ∀ j, j ∈ xs) (h : Elim.Systems xs w A a) :
    cramerWords xs w A a =
      ((word A.det,fun j => word (A.updateCol j a).det),Elim.batch xs A a * fee w) := by
  have eval (j : κ) := (det_from_trace all (h.2 j)).1
  simp only [cramerWords,collectWords_eq all,(det_from_trace all h.1).1,eval,Elim.batch,add_mul]
  congr 1
  have aux (ys : List κ) :
      (ys.map fun j => (Elim.measure xs (A.updateCol j a)).2 * fee w).sum =
        (ys.map fun j => (Elim.measure xs (A.updateCol j a)).2).sum * fee w := by
    induction ys with
    | nil => simp
    | cons j ys ih => simp only [List.map_cons,List.sum_cons,ih,add_mul]
  rw [aux]

def unpackRat (u : Fraction) := Rat.divInt u.1 u.2

@[noinline] def vector (ks : List κ) (b : ℕ) (P : Elim.Mat κ) (v : κ → ℚ) :=
  let t := cramerWords ks b P v
  let z := Elim.store ks (0 : ℚ) fun j => unpackRat (ratio (b+1) (t.1.2 j) t.1.1).1
  (z.1,t.2 + z.2 * scalarFee b)

theorem quotients (all : ∀ j, j ∈ xs) (h : Elim.Systems xs w A a) (j : κ) :
    let q := ratio (w+1) (word (A.updateCol j a).det) (word A.det)
    unpackRat q.1 = A.det⁻¹ * (A.updateCol j a).det ∧ q.2 ≤ scalarFee w := by
  have d := (det_from_trace all h.1).2
  have n := (det_from_trace all (h.2 j)).2
  refine ⟨?_,(scalar_cost n d).2.1⟩
  rw [(ratio_spec n d).1,unpackRat,word,Rat.num_divInt_den,div_eq_mul_inv,mul_comm]

theorem vector_eq (all : ∀ j, j ∈ xs) (h : Elim.Systems xs w A a) :
    vector xs w A a =
      ((Elim.direction xs A a).1,Elim.batch xs A a * fee w + xs.length * scalarFee w) := by
  have len (f : κ → ℚ) : (Elim.store xs 0 f).2 = xs.length := by simp [Elim.store]
  simp only [vector,cramerWords_eq all h,Elim.direction,Elim.determinant_eq all,
    Elim.store_eq all,len]
  exact Prod.ext (funext fun j => (quotients all h j).1) rfl

variable {ι : Type*} [Fintype ι]

def recover (ks : List κ) (b : ℕ) (T : Matrix ι κ ℤ) (c : ι → ℤ) :=
  let t := cramerWords ks b ((Tᵀ*T).map (Int.castRingHom ℚ)) (fun j => ((Tᵀ *ᵥ c) j : ℚ))
  ((t.1.1.1.natAbs,fun j => (t.1.2 j).1.natAbs),t.2)

theorem recover_eq (all : ∀ j, j ∈ xs) (T : Matrix ι κ ℤ) (c : ι → ℤ)
    (h : Elim.Systems xs w ((Tᵀ*T).map (Int.castRingHom ℚ)) (fun j => ((Tᵀ *ᵥ c) j : ℚ))) :
    recover xs w T c =
      (Elim.normal xs T c,Elim.batch xs ((Tᵀ*T).map (Int.castRingHom ℚ))
        (fun j => ((Tᵀ *ᵥ c) j : ℚ)) * fee w) := by
  have eq (G : Matrix κ κ ℤ) (v : κ → ℤ) (j : κ) :
      (G.map (Int.castRingHom ℚ)).updateCol j (fun k => (v k : ℚ)) =
        (G.updateCol j v).map (Int.castRingHom ℚ) := by
    ext u l
    by_cases e : l = j
    · subst l; simp
    · simp [e]
  simp only [recover,cramerWords_eq all h,Elim.normal,Elim.store_eq all,Elim.intDet,
    Elim.determinant_eq all,eq,word]

#print axioms cramerWords_eq
#print axioms vector_eq
#print axioms recover_eq
end CorrelationClustering.Astra.Exec.Bits
