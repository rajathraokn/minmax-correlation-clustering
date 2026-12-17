import CorrelationClustering.AstraPartitionTrace

namespace CorrelationClustering.Astra.Exec.Bits.Radial

variable {V : Type*} [DecidableEq V]

def meterCover (xs : List V) (d : V → V → ℚ) (U : Finset V) (L k : ℕ) :
    ℕ → Finset V → ((List (Pass V) × ℕ) × ℕ) × ℕ
  | 0, _ => ((([],0),0),0)
  | j+1, T =>
    let p := meterPartition xs d (enumerate xs U) T (2*k) L 1 2
    let a := meterCover xs d U L k j (T \ p.1.1.1.2)
    (((p.1.1.1 :: a.1.1.1,p.1.1.2+a.1.1.2),p.1.2+a.1.2),p.2+a.2)

theorem meterCover_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (U : Finset V) (m k Z L j : ℕ) (T : Finset V)
    (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let a := meterCover xs d U L k j T
    a.1 = cover xs d U L k j T ∧ a.2 ≤ a.1.1.2 * (room xs d m k Z)^4 := by
  induction j generalizing T with
  | zero => simp [meterCover,cover]
  | succ j ih =>
    let p := meterPartition xs d (enumerate xs U) T (2*k) L 1 2
    obtain ⟨eq,u⟩ := meterPartition_spec all nd d (enumerate xs U) T m k Z (2*k) L 1 2
      (Or.inr le_rfl) hl
    obtain ⟨e,v⟩ := ih (T \ p.1.1.1.2)
    unfold p at e
    dsimp only [meterCover,cover]
    constructor
    · simp only [e]
      simp only [eq]
    · rw [Nat.add_mul]
      exact Nat.add_le_add u v

def meterSelect (xs : List V) (U : Finset V) (f : V → Bool × ℕ) :=
  let rows := (enumerate xs U).map (fun x => (x,f x))
  (((rows.filter (fun r => r.2.1)).map Prod.fst).toFinset,
    (rows.map (fun r => r.2.2)).sum)

theorem meterSelect_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (U : Finset V) (f : V → Bool × ℕ) (p : V → Prop) [DecidablePred p]
    (C : ℕ) (h : ∀ x, ((f x).1 = true ↔ p x) ∧ (f x).2 ≤ C) :
    (meterSelect xs U f).1 = U.filter p ∧ (meterSelect xs U f).2 ≤ U.card*C := by
  have clean : (enumerate xs U).Nodup := nd.filter _
  constructor
  · ext y
    simp only [meterSelect,List.mem_toFinset,List.mem_map,List.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨r,⟨⟨x,hx,rfl⟩,hp⟩,rfl⟩
      exact ⟨of_decide_eq_true (List.mem_filter.mp hx).2,(h x).1.mp hp⟩
    · rintro ⟨hy,hp⟩
      exact ⟨(y,f y),⟨⟨y,by simp [enumerate,all,hy],rfl⟩,(h y).1.mpr hp⟩,rfl⟩
  · simp only [meterSelect,List.map_map,Function.comp_def,← List.sum_toFinset _ clean,enum_eq all]
    simpa using (Finset.sum_le_sum (s := U) (g := fun _ => C) (fun x _ => (h x).2))

def meterLight (xs : List V) (d : V → V → ℚ) (U : Finset V) (L M : ℕ) :=
  meterSelect xs U (fun x =>
    let row := meterCount xs (fun a b => d b a) U 1 L x
    (decide (row.1 ≤ M),row.2))

theorem meterLight_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (U : Finset V) (m k Z L M : ℕ) (hl : L ≤ 32768*Z) :
    let a := meterLight xs d U L M
    a.1 = light d U L M ∧ a.2 ≤ xs.length * xs.length * (room xs d m k Z)^4 := by
  intro a
  have bound : U.card ≤ xs.length := Ratio.size_bound all U
  suffices a.1 = light d U L M ∧ a.2 ≤ U.card*(U.card*(room xs d m k Z)^4) by
    rw [Nat.mul_assoc]
    exact ⟨this.1,this.2.trans (Nat.mul_le_mul bound (Nat.mul_le_mul_right _ bound))⟩
  apply meterSelect_spec all nd
  intro x
  simp only [meterCount_spec all nd,decide_eq_true_eq,ball]
  refine ⟨trivial,ball_sum U _ _ ?_⟩
  intro y _
  exact room_test all d m k Z x y (by omega) (Or.inl hl)

def meterGrid (xs : List V) (d : V → V → ℚ) (S : Finset V) (m u L k M : ℕ) :=
  let pts := enumerate xs S
  let p := meterPartition xs d pts pts.toFinset m u k m
  let U := pts.toFinset \ p.1.1.1.2
  let t := meterLight xs d U (256*u) M
  let a := meterCover xs d U L k k t.1
  (((((p.1.1.1.1,U),a.1.1.1),p.1.1.2+a.1.1.2),p.1.2+a.1.2),p.2+t.2+a.2)

theorem meterGrid_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (S : Finset V) (m k Z M : ℕ) :
    let a := meterGrid xs d S m (128*Z) (lightZ k Z) k M
    a.1 = compute xs d S m (128*Z) (lightZ k Z) k M ∧
    a.2 ≤ (a.1.1.2 + xs.length * xs.length) * (room xs d m k Z)^4 := by
  let pts := enumerate xs S
  let p := meterPartition xs d pts pts.toFinset m (128*Z) k m
  let U := pts.toFinset \ p.1.1.1.2
  let t := meterLight xs d U (256*(128*Z)) M
  obtain ⟨eq,u⟩ := meterPartition_spec all nd d pts pts.toFinset m k Z m (128*Z) k m
    (Or.inl le_rfl) (Or.inl (by omega))
  obtain ⟨e,v⟩ := meterLight_spec all nd d U m k Z (256*(128*Z)) M (by omega)
  obtain ⟨f,w⟩ := meterCover_spec all nd d U m k Z (lightZ k Z) k t.1 (Or.inr rfl)
  constructor
  · dsimp only [t,U,p,pts] at f e eq
    simp only [meterGrid,f]
    simp only [e]
    simp only [eq,compute]
  · apply (Nat.add_le_add (Nat.add_le_add u v) w).trans
    dsimp only [meterGrid,t,U,p,pts]
    exact le_of_eq (by ring)

#print axioms meterCover_spec
#print axioms meterSelect_spec
#print axioms meterLight_spec
#print axioms meterGrid_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
