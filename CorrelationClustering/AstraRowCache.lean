import CorrelationClustering.AstraScanCuts

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Return a measured reader, and the sum of the construction charges. -/
@[noinline] def saved (cmp : ι → ι → Bool × ℕ) (is : List ι) (d : α) (f : ι → α × ℕ) :=
  let t := is.map fun i => (i,f i)
  (fun j => let z := paidRead cmp j (d,0) t; (z.1.1,z.2),(t.map fun z => z.2.2).sum)

theorem saved_spec {cmp : ι → ι → Bool × ℕ} {k : ℕ} (ok : KeyCost cmp k)
    {is : List ι} (all : ∀ i, i ∈ is) (d : α) (f : ι → α × ℕ) (j : ι) :
    let z := saved cmp is d f
    (z.1 j).1 = (f j).1 ∧ (z.1 j).2 ≤ is.length*k+1 ∧ z.2 = (charged is d f).2 := by
  let t := is.map fun i => (i,f i)
  obtain ⟨eq,le⟩ := paidRead_spec ok j (d,0) t
  have v : Elim.read j (d,0) t = f j := congrFun (Elim.store_eq all (d,0) f) j
  rw [v] at eq
  rw [show t.length = is.length by simp [t]] at le
  have h := congrArg Prod.fst eq
  exact ⟨h,le,rfl⟩

def cacheMask (rc : ι → ι → Bool × ℕ) (ids s : List ι) :=
  saved rc ids false fun i => hasKey rc i s

theorem cacheMask_spec {rc : ι → ι → Bool × ℕ} {a : ℕ} (ok : KeyCost rc a)
    {ids : List ι} (all : ∀ i, i ∈ ids) (s : List ι) (len : s.length ≤ ids.length) :
    let z := cacheMask rc ids s
    (fun i => (z.1 i).1) = (fun i => decide (i ∈ s.toFinset)) ∧
    (∀ i, (z.1 i).2 ≤ ids.length*a+1) ∧ z.2 ≤ flagsFee ids.length a := by
  have h (i : ι) := saved_spec ok all false (fun j => hasKey rc j s) i
  refine ⟨funext fun i => ?_,fun i => (h i).2.1,(flags_spec ok all s len).2⟩
  simpa only [List.mem_toFinset] using (h i).1.trans (hasKey_spec ok i s).1

def cacheRows (rc : ι → ι → Bool × ℕ) (kc : κ → κ → Bool × ℕ)
    (ids : List ι) (ks : List κ) (f : ι → κ → ℤ × ℕ) :=
  let t := saved rc ids (fun _ : κ => ((0 : ℤ),0)) fun i => saved kc ks 0 (f i)
  (fun i j => let r := t.1 i; let c := r.1 j; (c.1,r.2+c.2),t.2)

theorem cacheRows_spec {rc : ι → ι → Bool × ℕ} {kc : κ → κ → Bool × ℕ}
    {a b : ℕ} (row : KeyCost rc a) (key : KeyCost kc b)
    {ids : List ι} {ks : List κ} (ri : ∀ i, i ∈ ids) (kj : ∀ j, j ∈ ks)
    (f : ι → κ → ℤ × ℕ) :
    let t := cacheRows rc kc ids ks f
    (∀ i j, (t.1 i j).1 = (f i j).1 ∧ (t.1 i j).2 ≤ (ids.length*a+1)+(ks.length*b+1)) ∧
    t.2 = (charged ids (fun _ : κ => (0 : ℤ)) fun i => charged ks 0 (f i)).2 := by
  refine ⟨fun i j => ?_,?_⟩
  · have u := saved_spec row ri (fun _ : κ => ((0 : ℤ),0)) (fun l => saved kc ks 0 (f l)) i
    have v := saved_spec key kj 0 (f i) j
    simp only [cacheRows,u.1]
    exact ⟨v.1,Nat.add_le_add u.2.1 v.2.1⟩
  · simp only [cacheRows,saved,charged,List.map_map,Function.comp_def]

#print axioms saved_spec
#print axioms cacheMask_spec
#print axioms cacheRows_spec
end CorrelationClustering.Astra.Exec.Bits
