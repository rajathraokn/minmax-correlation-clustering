import CorrelationClustering.AstraProgram

namespace CorrelationClustering.Astra.Exec
variable {V A I : Type*} {vs : List V}

/-- Association lists evaluate each listed job before looking up its value. -/
def fetch [DecidableEq I] (fallback : A) (key : I) : List (I × A) → A
  | [] => fallback
  | (x,a) :: tail => if x = key then a else fetch fallback key tail

theorem fetch_map [DecidableEq I] (fallback : A) (f : I → A) (keys : List I)
    (key : I) (h : key ∈ keys) :
    fetch fallback key (keys.map (fun x => (x,f x))) = f key := by
  induction keys with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.map_cons,fetch]
    split
    · subst x; rfl
    · exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm (by assumption)))

def memo [DecidableEq I] (xs : List I) (f fallback : I → A) : I → A :=
  let cache := xs.map (fun x => (x,f x))
  fun x => fetch (fallback x) x cache

theorem memo_eq [DecidableEq I] {xs : List I} (all : ∀ x, x ∈ xs) (f fallback : I → A) :
    memo xs f fallback = f :=
  funext fun x => fetch_map (fallback x) f xs x (all x)

variable [DecidableEq V]

/-- One job per certified vertex. The request queue coalesces identical sets. -/
def jobs (xs : List V) (U : Finset V) (ps : List (Pass V)) :=
  ps.flatMap fun p => (enumerate xs p.2).map fun c => U.filter (fun v => p.1 v = p.1 c)

theorem jobs_le (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (U : Finset V)
    (d : V → V → ℚ) (points : List V) (m : ℕ) (D t : ℚ) (k : ℕ) (T : Finset V) :
    (jobs vs U (Grid.cover d points m D t k T)).length ≤ T.card := by
  induction k generalizing T with
  | zero => simp [Grid.cover,jobs]
  | succ k ih =>
    let p := Grid.partition d points T m D t (1/2)
    have sub : p.2 ⊆ T := Finset.filter_subset _ _
    have len : (enumerate vs p.2).length = p.2.card := by
      rw [← List.toFinset_card_of_nodup (show (enumerate vs p.2).Nodup from nd.filter _),enum_eq all]
    rw [Grid.cover,jobs,List.flatMap_cons,List.length_append,List.length_map]
    apply le_trans (Nat.add_le_add (le_of_eq len) (ih (T \ p.2)))
    rw [Finset.card_sdiff sub]
    have := Finset.card_le_card sub
    omega

def requests (xs : List V) (U : Finset V) (ps : List (Pass V)) :=
  (jobs xs U ps).dedup

theorem requests_bound (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (U : Finset V)
    (d : V → V → ℚ) (R t : ℚ) (k M : ℕ) :
    (requests vs U (passes vs d U R t k M)).length ≤ vs.length := by
  apply le_trans (List.dedup_sublist _).length_le
  apply le_trans (jobs_le all nd U d _ _ _ _ _ _)
  rw [← List.toFinset_card_of_nodup nd]
  exact Finset.card_le_card fun v _ => List.mem_toFinset.mpr (all v)

theorem codes_ext (all : ∀ x, x ∈ vs) (U : Finset V) (ps : List (Pass V))
    {f g : Finset V → V → V} (eq : ∀ S ∈ requests vs U ps, f S = g S) :
    codes U f ps = codes U g ps := by
  funext x
  apply List.map_congr_left
  intro p hp
  have e : (fun i => if ∃ c ∈ p.2, p.1 c = i then f (U.filter (fun v => p.1 v = i)) else id) =
      (fun i => if ∃ c ∈ p.2, p.1 c = i then g (U.filter (fun v => p.1 v = i)) else id) := by
    funext i
    split
    next hit =>
      obtain ⟨c,hc,rfl⟩ := hit
      apply eq
      rw [requests,List.mem_dedup,jobs,List.mem_flatMap]
      exact ⟨p,hp,List.mem_map.mpr ⟨c,by simp [enumerate,all,hc],rfl⟩⟩
    rfl
  unfold mark
  rw [e]

abbrev Result (V : Type*) := (V → V) × ℕ

/-- Cache the requested child solutions together with their charges. -/
def batch (sets : List (Finset V)) (child : Finset V → Result V) :=
  let tab := sets.map (fun S => (S,child S))
  (fun S => (fetch (id,0) S tab).1, (tab.map (fun x => x.2.2)).sum)

theorem batch_spec (sets : List (Finset V)) (child : Finset V → Result V)
    (g : Finset V → V → V) (C : ℕ)
    (h : ∀ S, (child S).1 = g S ∧ (child S).2 ≤ C) :
    (∀ S ∈ sets, (batch sets child).1 S = g S) ∧
    (batch sets child).2 ≤ sets.length * C := by
  constructor
  · intro S hs
    exact (congrArg Prod.fst (fetch_map (id,0) child sets S hs)).trans (h S).1
  · induction sets with
    | nil => simp [batch]
    | cons S sets ih =>
      simp only [batch,List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul] at ih ⊢
      rw [add_comm _ C]
      exact Nat.add_le_add (h S).2 ih

#print axioms requests_bound
#print axioms codes_ext
#print axioms batch_spec
end CorrelationClustering.Astra.Exec
