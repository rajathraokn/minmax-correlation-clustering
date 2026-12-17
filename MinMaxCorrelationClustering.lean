import PSky

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

noncomputable def optimalLoad (G : SignedGraph (Fin n)) : ℕ :=
  Finset.univ.inf' (⟨id,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n → Fin n)).Nonempty)
    G.maxCost

def outputBits (g : Fin n → Fin n) := twigIds (barkVec g)

theorem outputBits_injective : Function.Injective (outputBits (n := n)) := by
  intro g h e
  have eq := congrArg (List.map (fun x : List Bool => value x.tail)) (slate_injective e)
  change List.map _ ((barkVec g).map fun i => true :: i.bits) =
    List.map _ ((barkVec h).map fun i => true :: i.bits) at eq
  simp only [List.map_map,Function.comp_def,List.tail_cons,value_bits,List.map_id_fun] at eq
  change List.map id (barkVec g) = List.map id (barkVec h) at eq
  rw [List.map_id,List.map_id] at eq
  exact (bark_read g).symm.trans ((congrArg (barkDecode (n := n)) eq).trans (bark_read h))

/-- Deterministic vertex-wise min-max correlation clustering on signed simple graphs.
The exponent constant is chosen before ε and the machine before the graph. -/
theorem astra_minmax :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ (r : ℕ) (C : ℝ) (B : ℕ),
      ∀ {n : ℕ} (G : SignedGraph (Fin n)), ∃ g : Fin n → Fin n,
        (G.maxCost g : ℝ) ≤ C * (n : ℝ)^ε * optimalLoad G ∧
        (optimalLoad G = 0 → G.maxCost g = 0) ∧
        (2 ≤ n → ∃ t ≤ B * n^(d*⌈1/min ε 1⌉₊),
          Nonempty (Turing.TM2OutputsInTime (astraMachine r)
            (flareInput G) (some (outputBits g)) t)) := by
  refine ⟨800360*(14*astraTime.natDegree), ?_⟩
  intro ε he
  let δ := min ε 1
  let r := ⌈4/δ⌉₊
  refine ⟨r,multiplier δ r,(clockStages r+3)*astraTime.eval 678,?_⟩
  intro n G
  obtain ⟨q,_,hq⟩ := Finset.exists_mem_eq_inf'
    (⟨id,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n → Fin n)).Nonempty) G.maxCost
  have hopt : optimalLoad G = G.maxCost q := hq
  obtain ⟨_,_,bound,run⟩ := astra_runtime G ε he q
  rw [← hopt] at bound
  refine ⟨vectorLabels (zOutput G r).1,bound,?_,?_⟩
  · intro hz
    rw [hz,Nat.cast_zero,mul_zero] at bound
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast bound)
  · rw [mul_right_comm 800360 (14*astraTime.natDegree)]
    exact run

end CorrelationClustering.Astra.Exec.Bits.Radial.Device
