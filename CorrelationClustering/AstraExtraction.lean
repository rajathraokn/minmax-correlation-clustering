import CorrelationClustering.AstraTightRows
import CorrelationClustering.AstraBinaryScan

namespace CorrelationClustering.Astra.LP.Face
open Matrix
variable {V : Type*} [DecidableEq V] {vs : List V} {r : ℕ}

abbrev Vars (xs : List V) (r : ℕ) := ↥(columns xs r).toFinset
abbrev Ids (rs : List (Row V)) := ↥rs.toFinset

def dense (xs : List V) (r : ℕ) (rs : List (Row V)) : Matrix (Ids rs) (Vars xs r) ℤ :=
  Matrix.of fun i j => entry j.1 i.1.terms

def right (rs : List (Row V)) (i : Ids rs) := i.1.bound

def indices (rs : List (Row V)) : List (Ids rs) :=
  rs.attach.map fun i => ⟨i.1,List.mem_toFinset.mpr i.2⟩

theorem indices_all (rs : List (Row V)) (i : Ids rs) : i ∈ indices rs := by
  refine List.mem_map.mpr ⟨⟨i.1,List.mem_toFinset.mp i.2⟩,List.mem_attach _ _,rfl⟩

theorem indices_size (rs : List (Row V)) : (indices rs).length = rs.length := by
  simp [indices]

def height (n : ℕ) := (n+3)*(n+1)

theorem dense_bound (xs : List V) (rs : List (Row V)) (sm : Small xs.length r rs)
    (i : Ids rs) (j : Vars xs r) : |dense xs r rs i j| ≤ height xs.length := by
  have h := sm i.1 (List.mem_toFinset.mp i.2)
  apply le_trans (entry_bound j.1 i.1.terms (xs.length+1) (fun t ht => (h.2.2 t ht).1))
  unfold height
  exact_mod_cast Nat.mul_le_mul_right (xs.length+1) h.1

theorem dense_iff (all : ∀ x, x ∈ vs) (rs : List (Row V)) (sm : Small vs.length r rs)
    (w : Col V → ℝ) :
    Holds w rs ↔ ∀ i, value (dense vs r rs) (fun j => w j.1) i ≤ right rs i := by
  have eq (i : Ids rs) : value (dense vs r rs) (fun j => w j.1) i =
      (i.1.terms.map fun t => (t.1 : ℝ) * w t.2).sum := by
    apply entry_dot (columns vs r).toFinset _ _ w
    intro t ht
    exact List.mem_toFinset.mpr ((columns_spec all r _).mpr
      (((sm i.1 (List.mem_toFinset.mp i.2)).2.2 t ht).2))
  simp only [eq,right]
  exact ⟨fun h i => h i.1 (List.mem_toFinset.mp i.2),
    fun h row mem => h ⟨row,List.mem_toFinset.mpr mem⟩⟩

theorem dense_cube (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    let rs := rows vs pos neg B r
    InCube (dense vs r rs) (right rs) := by
  let U := (columns vs r).toFinset
  intro rs x feas j
  let w := fun c => if h : c ∈ U then x ⟨c,h⟩ else 0
  have holds := (dense_iff all rs (rows_small all nd pos neg B r hb) w).mpr (by
    have restrict : (fun i : Vars vs r => w i.1) = x := funext fun i => dif_pos i.2
    rw [restrict]
    exact feas)
  obtain ⟨J,eq,valid,up,_⟩ := (realizes_iff _ _ _ _ _).mp ((rows_iff _ all nd _ _ _ _).mp holds)
  obtain ⟨⟨h,a,c,d,e⟩,hj⟩ := j
  have len : h.length ≤ r := (columns_spec all _ _).mp (List.mem_toFinset.mp hj)
  have val := eq h len a c d e
  simp only [w,U,dif_pos hj] at val
  rw [← val]
  exact ⟨(J h).nonneg _ _ _ _,valid.bounded up h len _ _ _ _⟩

#print axioms dense_iff
#print axioms dense_cube
end CorrelationClustering.Astra.LP.Face

namespace CorrelationClustering.Astra.LP.Face
open Exec
variable {ι V : Type*} [DecidableEq ι] [DecidableEq V] {vs : List V}

/-- Count only the decision calls, including a failed attempt to impose
equality on a row. The next mask depends on the answer. -/
def counted (ask : Finset ι → Bool) : List ι → Finset ι → Finset ι × ℕ
  | [], s => (s,0)
  | i::is, s =>
    let z := counted ask is (if ask (insert i s) then insert i s else s)
    (z.1,z.2+1)

theorem counted_eq (ask : Finset ι → Bool) (is : List ι) (s : Finset ι) :
    counted ask is s = (grow ask is s,is.length) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp only [counted,ih,grow,List.length_cons]

def rowCap (n r : ℕ) := n*(n+2) + (n^2+1)^r * (n^4*(n+8))

theorem questions (xs : List V) (pos neg : V → Finset V) (r B : ℕ)
    (ask : Finset (Ids (rows xs pos neg B r)) → Bool) :
    (counted ask (indices (rows xs pos neg B r)) ∅).2 ≤ rowCap xs.length r := by
  rw [counted_eq,indices_size]
  exact rows_bound xs pos neg B r

theorem questions_power (n r : ℕ) :
    (n+1)*rowCap n r ≤ (n+524288)^(4*r+16) := by
  have cap : rowCap n r ≤ checkCap n r := Nat.le_mul_of_pos_right _ (by omega : 0 < n+4)
  have terms := Nat.mul_le_mul_left (n+1) (cap.trans (Nat.le_add_left _ (genCap n r)))
  exact terms.trans ((Nat.le_add_right _ _).trans (scan_power n r))

#print axioms counted_eq
#print axioms questions_power
end CorrelationClustering.Astra.LP.Face

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V} {r : ℕ}

abbrev WeakFamily (xs : List V) (r : ℕ) :=
  ∀ rs : List (Row V), Weak (Ids rs) (Vars xs r)

def WeakFor (xs : List V) (r : ℕ) (oracle : WeakFamily xs r) (pos neg : V → Finset V) :=
  ∀ B ≤ xs.length,
    let rs := rows xs pos neg B r
    WeakOn (dense xs r rs) (right rs) (height xs.length) (oracle rs)

def packPoint (xs : List V) (r : ℕ) (out : ℕ × (Vars xs r → ℕ)) : Packet xs r :=
  encode xs r (out.1,fun c => if h : c ∈ (columns xs r).toFinset then out.2 ⟨c,h⟩ else 0)

def fromWeak (xs : List V) (r : ℕ) (oracle : WeakFamily xs r) : Routine xs r :=
  fun rs => packPoint xs r (solve (dense xs r rs) (right rs) (height xs.length)
    (oracle rs) (indices rs))

theorem packPoint_eq (all : ∀ x, x ∈ vs) (out : ℕ × (Vars vs r → ℕ))
    (hd : 0 < out.1) (le : out.1 ≤ 2^bitBound vs.length r) (small : ∀ i, out.2 i ≤ out.1)
    (j : Vars vs r) :
    decode (bitBound vs.length r) (unpack (packPoint vs r out)) j.1 =
      out.2 j / (out.1 : ℚ) := by
  have len := (columns_spec all r j.1).mp (List.mem_toFinset.mp j.2)
  unfold packPoint
  rw [read_encode all _ _ len]
  simp only [decode,max_eq_right (show 1 ≤ out.1 from hd),min_eq_right le,dif_pos j.2,
    min_eq_right (small j)]

theorem weak_succeeds (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (oracle : WeakFamily vs r) (ok : WeakFor vs r oracle pos neg) :
    Succeeds (fromWeak vs r oracle) pos neg := by
  intro B hb rs pass possible
  let A := dense vs r rs
  let b := right rs
  let M := height vs.length
  have sm : Small vs.length r rs := rows_small all nd pos neg B r hb
  obtain ⟨p,hp⟩ := possible
  have holds := (check_iff _ _).mp hp
  have hit : Hit A b ∅ := ⟨_,(dense_iff all rs sm _).mp holds,by simp⟩
  let out := solve A b M (oracle rs) (indices rs)
  obtain ⟨hd,cap,small,feas⟩ := solve_spec A b M
    (by unfold M height; exact Nat.mul_pos (by omega) (by omega))
    (dense_bound vs rs sm) (dense_cube all nd pos neg B r hb) (oracle rs)
    (ok B hb) _ (indices_all rs) hit
  have le : out.1 ≤ 2^bitBound vs.length r := by
    refine (cap.trans (den_bits _ _ _)).trans ?_
    have cols := (List.toFinset_card_le _).trans (columns_bound vs r)
    have size := (List.toFinset_card_le _).trans (rows_bound vs pos neg B r)
    simp only [Vars,Ids,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul cols (Nat.add_le_add_right (Nat.add_le_add cols size) _))
  change check (decode _ (unpack (packPoint vs r out))) rs = true
  apply (check_iff _ _).mpr
  apply (dense_iff all rs sm _).mpr
  have eq : (fun j : Vars vs r =>
      (decode (bitBound vs.length r) (unpack (packPoint vs r out)) j.1 : ℝ)) =
      (fun j => out.2 j / (out.1 : ℝ)) := by
    funext j
    rw [packPoint_eq all out hd le small j]
    simp
  rw [eq]
  exact feas

/-- Only weak feasibility for the doubled systems is required. The
verification count excludes both weak solves and determinant evaluation. -/
theorem weak_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (small : ε ≤ 1) (oracle : WeakFamily (List.finRange n) ⌈4/ε⌉₊)
    (ok : WeakFor (List.finRange n) ⌈4/ε⌉₊ oracle G.pos G.neg) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let proc := fromWeak (List.finRange n) r oracle
    let out := bitRun proc G.pos G.neg
    (G.maxCost out.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    out.1 = (checked proc G.pos G.neg).1 ∧
    out.2 ≤ ((max n 2)^⌈1400/ε⌉₊)^2 ∧
    (checked proc G.pos G.neg).2 ≤ (max n 2)^⌈1400/ε⌉₊ :=
  bitRun_fin G ε he small _ (weak_succeeds (by simp) (List.nodup_finRange n)
    G.pos G.neg oracle ok) q

#print axioms packPoint_eq
#print axioms weak_succeeds
#print axioms weak_fin
end CorrelationClustering.Astra.Exec
