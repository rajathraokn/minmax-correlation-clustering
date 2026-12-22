import Polylog.CallRows

namespace Polylog.Exact.Faces
open Finset
variable {I K : Type} [DecidableEq I] [DecidableEq K]

abbrev Call (I K : Type) := Finset (I ⊕ K) × ℕ

def scanLog (ask : Queries I K) (j : ℕ) :
    List (I ⊕ K) → Finset (I ⊕ K) → Finset (I ⊕ K) × List (Call I K)
  | [], s => (s,[])
  | i::l, s =>
    let t := insert i s
    let result := scanLog ask j l (if ask t j then t else s)
    (result.1,(t,j)::result.2)

theorem scanLog_spec (ask : Queries I K) (j : ℕ) (l : List (I ⊕ K)) (s) :
    let a := scanLog ask j l s
    a.1 = grow (fun t => ask t j) l s ∧ a.2.length = l.length ∧ ∀ c ∈ a.2, c.2 = j := by
  induction l generalizing s with
  | nil => simp [scanLog,grow]
  | cons i l ih =>
    obtain ⟨eq,len,mem⟩ := ih (if ask (insert i s) j then insert i s else s)
    simp only [scanLog,grow,eq,List.length_cons,len,List.forall_mem_cons,true_and]
    exact mem

def selectLog (l : List (I ⊕ K)) (ask : Queries I K) (cap : ℕ) :
    Option (Finset (I ⊕ K)) × List (Call I K) :=
  match probe ask cap with
  | none => (none,[(∅,cap)])
  | some w =>
    let z := Budget.searchLog (probe ask) (Nat.clog 2 (cap+1)) 0 cap w
    let y := scanLog ask z.1.1 l ∅
    (some y.1,(∅,cap)::((z.2.map fun j => (∅,j)) ++ y.2))

theorem search_upper {X : Type} (f : ℕ → Option X) (n lo hi : ℕ) (x : X) :
    (Budget.search f n lo hi x).1 ≤ hi := by
  induction n generalizing lo hi x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Budget.search]
    split
    next =>
      dsimp only
      split
      · exact ih _ hi x
      · exact (ih _ _ _).trans (by omega)
    next => exact le_rfl

theorem selectLog_spec (l : List (I ⊕ K)) (ask : Queries I K) (cap : ℕ) :
    let z := selectLog l ask cap
    z.1 = select l ask cap ∧ z.2.length ≤ Nat.clog 2 (cap+1)+l.length+1 ∧
      ∀ c ∈ z.2, c.2 ≤ cap := by
  unfold selectLog select locate
  cases eq : probe ask cap with
  | none => simp
  | some w =>
    let n := Nat.clog 2 (cap+1)
    let z := Budget.searchLog (probe ask) n 0 cap w
    let y := scanLog ask z.1.1 l ∅
    obtain ⟨search,len,inrange⟩ := Budget.searchLog_spec (probe ask) n 0 cap w
    obtain ⟨g,count,coords⟩ := scanLog_spec ask z.1.1 l ∅
    have le : z.1.1 ≤ cap := by unfold z; rw [search]; exact search_upper ..
    refine ⟨?_,?_,?_⟩
    · change some y.1 = some (grow (fun t => ask t (Budget.search (probe ask) n 0 cap w).1) l ∅)
      rw [← search]
      exact congrArg some g
    · change ((∅,cap)::((z.2.map fun j => (∅,j)) ++ y.2)).length ≤ n+l.length+1
      rw [List.length_cons,List.length_append,List.length_map]
      exact Nat.succ_le_succ (Nat.add_le_add len count.le)
    · intro c member
      rcases List.mem_cons.mp member with rfl|m
      · exact le_rfl
      rcases List.mem_append.mp m with a|b
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp a
        exact inrange j hj
      · exact (coords c b).trans_le le

end Polylog.Exact.Faces

namespace Polylog.Exact.Gram

def detBits (m n e : ℕ) := n*n + (m+e*2)*n

def capBits (m n e : ℕ) := n + (e+detBits m n e) + detBits m n e*2

theorem limit_le (m n e : ℕ) {M : ℕ} (le : M ≤ 2^e) : limit m n M ≤ 2^detBits m n e := by
  have sm : n.factorial ≤ (2^n)^n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have st : m*M^2 ≤ 2^(m+e*2) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left le _)
  unfold limit detBits
  rw [pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul sm (Nat.pow_le_pow_left st _)

theorem cap_le (m n e : ℕ) {M : ℕ} (le : M ≤ 2^e) :
    priceLimit m n M * limit m n M ^ 2 ≤ 2^capBits m n e := by
  have det := limit_le m n e le
  unfold priceLimit capBits
  rw [pow_add,pow_add _ n,pow_add _ e,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul le det))
    (Nat.pow_le_pow_left det _)

theorem levels (m n e : ℕ) {M : ℕ} (le : M ≤ 2^e) :
    Nat.clog 2 (priceLimit m n M * limit m n M ^ 2+1) ≤ capBits m n e+1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_succ 2 (capBits m n e)]
  have low : 1 ≤ 2^capBits m n e := one_le_pow₀ (by decide)
  have := cap_le m n e le
  omega

end Polylog.Exact.Gram
