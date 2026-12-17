import CorrelationClustering.AstraTickBall

namespace CorrelationClustering.Astra.Exec.Bits.Radial

theorem scan_map {α β : Type*} (f : α → Bool × ℕ) (g : β → Bool × ℕ)
    (toVal : α → β) (ls : List α) (eq : ∀ i ∈ ls, g (toVal i) = f i) :
    let a := Ratio.scan f ls
    Ratio.scan g (ls.map toVal) = ((a.1.1.map toVal,a.1.2),a.2) := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    have step := ih (fun i hi => eq i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,Ratio.scan,eq x List.mem_cons_self,step]
    cases (f x).1 <;> rfl

variable {V : Type*} [DecidableEq V]

def ticks (m : ℕ) := (List.range m).map fun i => (midpoint m i).1

def search (xs : List V) (d : V → V → ℚ) (U T : Finset V) (L p q m : ℕ) :=
  Ratio.scan (score xs d U T L p q) (ticks m)

theorem search_eq (xs : List V) (d : V → V → ℚ) (U T : Finset V) (L p q m : ℕ) :
    let D : ℚ := 8*m*(1/(L : ℚ))
    let a := search xs d U T L p q m
    Ratio.scan (Ratio.passes xs d U T D (1/L) p q) ((List.range m).map (Grid.mid D (1/L))) =
      ((a.1.1.map (fun j => atTick j L),a.1.2),a.2) := by
  intro D a
  have e : (List.range m).map (Grid.mid D (1/L)) =
      (ticks m).map (fun j => atTick j L) := by
    simp [ticks,List.map_map,Function.comp_def,midpoint_eq,D]
  rw [e]
  apply scan_map
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  exact (hit_eq xs d U T L p q m i (List.mem_range.mp hi)).symm

theorem fallback (x : Option ℕ) (L : ℕ) :
    (x.map (fun j => atTick j L)).getD 0 = atTick (x.getD 0) L := by
  cases x <;> simp [atTick]

theorem search_le (xs : List V) (d : V → V → ℚ) (U T : Finset V) (L p q m : ℕ) :
    (search xs d U T L p q m).1.1.getD 0 ≤ 4*m := by
  have le (j) (h : j ∈ ticks m) : j ≤ 4*m := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    rw [midpoint_spec]
    have := List.mem_range.mp hi
    dsimp only
    omega
  unfold search
  generalize ticks m = ls at *
  induction ls with
  | nil => simp [Ratio.scan]
  | cons j ls ih =>
    rw [Ratio.scan]
    split
    · exact le j List.mem_cons_self
    · exact ih (fun i hi => le i (List.mem_cons_of_mem _ hi))

#print axioms search_eq
#print axioms search_le
end CorrelationClustering.Astra.Exec.Bits.Radial
