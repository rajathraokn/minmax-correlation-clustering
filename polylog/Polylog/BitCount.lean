import Polylog.BitMaximum

namespace Polylog.Exact.Unary
open OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open WordList.Fold

def tick (x : Word) := true :: accum x
noncomputable def tick_machine : PolyComputes tick :=
  accum_computes.comp (WordOperations.prefix_computes true)

theorem fold (xs : List Word) (n : ℕ) :
    xs.foldl (operation tick []) (List.replicate n true) = List.replicate (n+xs.length) true := by
  induction xs generalizing n with
  | nil => rfl
  | cons w xs ih =>
    have step : operation tick [] (List.replicate n true) w = List.replicate (n+1) true := by
      change tick (pack [] w _) = _
      rw [tick,accum_pack,List.replicate_succ]
    rw [List.foldl_cons,step,ih,List.length_cons,show n+1+xs.length = n+(xs.length+1) by omega]

noncomputable def count (w : Word) :=
  WordList.Fold.run tick (3*Polynomial.X+2) (pack w [] [])

noncomputable def count_machine : PolyComputes count :=
  (pack_computes id_computes (const_computes []) (const_computes [])).comp
    (WordList.Fold.run_computes tick_machine (3*Polynomial.X+2))

theorem count_eq (ws : List Word) :
    count (WordList.encode ws) = List.replicate ws.length true := by
  have le := WordList.length_le_encode ws
  rw [count,WordList.Fold.run_encode _ _ _ _ _ ws.length]
  · simpa only [List.replicate_zero,Nat.zero_add] using fold ws 0
  · intro j
    change ((ws.take j).foldl (operation tick []) (List.replicate 0 true)).length ≤ _
    rw [fold,List.length_replicate,Nat.zero_add]
    exact List.length_take_le' _ _
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
      length_pack,List.length_nil]
    omega

end Polylog.Exact.Unary

namespace Polylog.Exact.Builds
open OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
variable {X : Type*} {s : X → Word} {K : X → Type} {n : X → ℕ}
    {e : ∀ x, Fin (n x) ≃ K x} {f : ∀ x, K x → Word}

theorem count (h : Builds s (fun x => series (e x) (f x))) :
    Builds s (fun x => List.replicate (n x) true) :=
  h.next Unary.count_machine (fun _ => by rw [series,Unary.count_eq,List.length_ofFn])

theorem maximum {a : ∀ x, K x → ℕ} [∀ x, Fintype (K x)]
    (h : Builds s (fun x => series (e x) (fun j => (a x j).bits))) :
    Builds s (fun x => (Finset.univ.sup (a x)).bits) := by
  refine h.next Maximum.max_machine (fun x => ?_)
  let l := List.ofFn fun i => a x (e x i)
  have link : series (e x) (fun j => (a x j).bits) = NaturalArray.encode l := by
    simp only [series,NaturalArray.encode,l,List.map_ofFn,Function.comp_def]
  have iff (b : ℕ) : Maximum.high l ≤ b ↔ Finset.univ.sup (a x) ≤ b := by
    simp only [Maximum.high_le,l,List.forall_mem_ofFn_iff,Finset.sup_le_iff,
      Finset.mem_univ,true_implies]
    exact ((e x).surjective.forall (p := fun j => a x j ≤ b)).symm
  rw [link,Maximum.max_eq,le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)]

theorem prod {a : ∀ x, K x → ℕ} [∀ x, Fintype (K x)]
    (h : Builds s (fun x => series (e x) (fun j => (a x j).bits))) :
    Builds s (fun x => (∏ j, a x j).bits) := by
  refine h.next NaturalArray.productWords_computes (fun x => ?_)
  let l := List.ofFn fun i => a x (e x i)
  have link : series (e x) (fun j => (a x j).bits) = NaturalArray.encode l := by
    simp only [series,NaturalArray.encode,l,List.map_ofFn,Function.comp_def]
  rw [link,NaturalArray.productWords_encode]
  exact congrArg Nat.bits ((Fin.prod_ofFn (fun i => a x (e x i))).trans ((e x).prod_comp (a x)))

end Polylog.Exact.Builds
