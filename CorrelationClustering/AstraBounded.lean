import CorrelationClustering.AstraWidths
import CorrelationClustering.AstraRates
import CorrelationClustering.AstraWitness

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- Read an integer denominator and nonnegative numerators. Enforce the
encoding bound before checking any proposal, including infeasible ones. -/
abbrev Proposal (V : Type*) := ℕ × (Col V → ℕ)
abbrev Oracle (V : Type*) := List (Row V) → Proposal V

def decode (b : ℕ) (p : Proposal V) : Col V → ℚ :=
  let D := min (2^b) (max 1 p.1)
  fun c => (min D (p.2 c) : ℕ) / (D : ℚ)

def limited (n r : ℕ) (oracle : Oracle V) : Solver V :=
  fun rs => decode (bitBound n r) (oracle rs)

omit [DecidableEq V] in
theorem decode_spec (b r : ℕ) (p : Proposal V) :
    ∃ D, 0 < D ∧ D ≤ 2^b ∧ Encoded (decode b p) r D :=
  ⟨_,lt_min (by positivity) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 p.1)),
    min_le_left _ _,fun c _ => ⟨_,min_le_left _ (p.2 c),rfl⟩⟩

/-- Bounding the proposals preserves feasibility for generated instances.
This theorem is existential. It does not choose a proposal efficiently. -/
theorem proposal_iff (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    (∃ w, check w (rows vs pos neg B r) = true) ↔
    ∃ p, check (decode (bitBound vs.length r) p) (rows vs pos neg B r) = true := by
  classical
  constructor
  · rintro ⟨w,ok⟩
    obtain ⟨D,u,hd,bound,grid,pass⟩ := (witness_bits all nd pos neg B r hb).mp
      ⟨_,(check_iff w _).mp ok⟩
    have get (c : Col V) : ∃ a : ℕ, a ≤ D ∧ (c.1.length ≤ r → u c = a / (D : ℚ)) := by
      by_cases len : c.1.length ≤ r
      · obtain ⟨a,le,e⟩ := grid c len
        exact ⟨a,le,fun _ => e⟩
      exact ⟨0,Nat.zero_le _,fun h => (len h).elim⟩
    choose num spec using get
    let p : Proposal V := (D,num)
    refine ⟨p,?_⟩
    rw [check,List.all_eq_true] at pass ⊢
    intro row hr
    have same : row.terms.map (fun t => (t.1 : ℚ) * decode (bitBound vs.length r) p t.2) =
        row.terms.map (fun t => (t.1 : ℚ) * u t.2) := by
      apply List.map_congr_left
      intro t ht
      have len := ((rows_small all nd pos neg B r hb row hr).2.2 t ht).2
      simp only [decode,p,max_eq_right (show 1 ≤ D from hd),min_eq_right bound,min_eq_right (spec t.2).1,
        (spec t.2).2 len]
    rw [same]
    exact pass row hr
  · rintro ⟨p,hp⟩
    exact ⟨_,hp⟩

/-- Only responses to feasible generated inputs need a correctness
guarantee. Every response is still checked. -/
def Finds (oracle : Oracle V) (xs : List V) (pos neg : V → Finset V) (r : ℕ) :=
  ∀ B ≤ xs.length,
    let rs := rows xs pos neg B r
    (∃ p, check (decode (bitBound xs.length r) p) rs = true) →
      check (limited xs.length r oracle rs) rs = true

theorem limited_complete (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r : ℕ) (oracle : Oracle V) (finds : Finds oracle vs pos neg r) :
    CompleteOn (limited vs.length r oracle) vs pos neg r :=
  fun B hb hw => finds B hb ((proposal_iff all nd pos neg B r hb).mp hw)

def tableBits (n r : ℕ) := (n+1)^r * (bitBound n r + 1)
def mixBits (n r : ℕ) := n+1 + (tableBits n r + n*(tableBits n r+1))

/-- Uniform width guarantee for every table in the evaluator's induction,
including entries reached by recursively expanding a mixture query. -/
def SafeState (n r s : ℕ) (w : Col V → ℚ) :=
  (∀ c : Col V, c.1.length ≤ s → Width (tableBits n r) (w c)) ∧
  ∀ qs : List V, qs.toFinset.Nonempty → qs.toFinset.card ≤ n →
    ∀ P ⊆ tree w qs, ∀ h : History V, h.length < s → ∀ a c x y : V,
    let m := ∑ e ∈ P, w (h ++ [e],a,c,x,y) / probability w e
    Width (mixBits n r) m ∧ Width (mixBits n r) (w (h,a,c,x,y) + m)

theorem reachable_width (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (G : SignedGraph V)
    (oracle : Oracle V) (B r : ℕ)
    (pass : accepted (limited vs.length r oracle) vs G.pos G.neg r B = true)
    (i s : ℕ) (w : Col V → ℚ) (depth : i+s = r)
    (path : TableAt vs.length r
      (limited vs.length r oracle (rows vs G.pos G.neg B r)) i s w) :
    SafeState vs.length r s w := by
  let initial := limited vs.length r oracle (rows vs G.pos G.neg B r)
  obtain ⟨J,eq,ok⟩ := (check_relaxation G all nd initial B r).mp pass
  obtain ⟨D,hd,bits,grid⟩ := decode_spec (bitBound vs.length r) r (oracle (rows vs G.pos G.neg B r))
  obtain ⟨A,E,b,valid,realized,he,le,enc,cap⟩ :=
    path_bits (by positivity) ok.valid eq hd bits grid path
  have high : b ≤ tableBits vs.length r := by
    exact (Nat.le_succ b).trans (cap.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))))
  have bound := le.trans (Nat.pow_le_pow_right (by decide) high)
  refine ⟨fun c h => (enc c h).width he bound,?_⟩
  intro qs ne size P sub h len a c x y
  cases s with
  | zero => omega
  | succ s =>
    exact mixture_width valid realized he bound enc qs ne size P sub h
      (Nat.le_of_lt_succ len) a c x y

theorem proposed_row_width (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (oracle : Oracle V) (B r : ℕ) (hb : B ≤ vs.length)
    (row : Row V) (hr : row ∈ rows vs pos neg B r)
    (ts : List (ℤ × Col V)) (sub : ts.Sublist row.terms) :
    let w := limited vs.length r oracle (rows vs pos neg B r)
    Width ((vs.length+3)*(vs.length+1)+bitBound vs.length r)
      (ts.map (fun t => (t.1 : ℚ)*w t.2)).sum := by
  obtain ⟨D,hd,bits,grid⟩ := decode_spec (bitBound vs.length r) r (oracle (rows vs pos neg B r))
  have small := rows_small all nd pos neg B r hb row hr
  exact row_width hd bits grid ts (sub.length_le.trans small.1)
    (fun t ht => small.2.2 t (sub.subset ht))

#print axioms proposal_iff
#print axioms limited_complete
#print axioms reachable_width
#print axioms proposed_row_width
end CorrelationClustering.Astra.Exec
