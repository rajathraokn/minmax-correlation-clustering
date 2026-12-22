import Polylog.VerdictRun

/-! Bisection needs two binary endpoints and no witness. The exact search clock equals the bit length of the initial upper endpoint, including zero. -/

namespace Polylog.Exact.BisectBits
open Compile Work Fund Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open BinaryArithmetic (value value_bits)
open ScaleInput (node add add_eq)
open MarkBits (timeWord)
open ActiveBits (atMost atMost_eq atMost_machine)
attribute [local irreducible] Lookup.pick Reader.walk Model.run

section
def move (ask : ℕ → Bool) (s : ℕ × ℕ) :=
  if s.2 ≤ s.1 then s else
  let m := (s.1+s.2)/2
  if ask m then (s.1,m) else (m+1,s.2)

def select (ask : ℕ → Bool) (H : ℕ) :=
  if ask H then some (((move ask)^[H.bits.length] (0,H)).2) else none

theorem clock (h : ℕ) : h.bits.length = Nat.clog 2 (h+1) := by
  rw [Nat.size_eq_bits_len]
  exact Nat.le_antisymm (Nat.size_le.mpr (Nat.le_pow_clog (by decide : 1 < 2) _))
    (Nat.clog_le_of_le_pow (Nat.lt_size_self h))

theorem inside (ask : ℕ → Bool) (H i : ℕ) :
    let s := (move ask)^[i] (0,H)
    s.1 ≤ s.2 ∧ s.2 ≤ H := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize (move ask)^[i] (0,H) = s at ih ⊢
    rcases s with ⟨l,h⟩
    simp only [move] at ih ⊢
    split
    · exact ih
    · split <;> dsimp only <;> omega

theorem selected_le {ask : ℕ → Bool} {H k : ℕ} (hit : select ask H = some k) : k ≤ H := by
  rw [select] at hit
  split at hit
  · rw [← Option.some.inj hit]
    exact (inside ask H H.bits.length).2
  · contradiction
end

/-! The endpoint keeps a successful witness implicitly. Testing it after bisection recovers exactly the old witness, even for a nonmonotone test. -/

section
variable {X : Type} (test : ℕ → Option X) (ask : ℕ → Bool) (H : ℕ)
    (ok : ∀ i ≤ H, ask i = (test i).isSome)

include ok in
theorem recover (n : ℕ) {l h : ℕ} {w : X} (le : l ≤ h) (bound : h ≤ H)
    (hi : test h = some w) :
    test (((move ask)^[n] (l,h)).2) = some (Budget.search test n l h w).2 := by
  induction n generalizing l h w with
  | zero => exact hi
  | succ n ih =>
    by_cases active : l < h
    · let m := (l+h)/2
      have low : l ≤ m := by unfold m; omega
      have top : m ≤ h := by unfold m; omega
      have yes := ok m (top.trans bound)
      rw [Function.iterate_succ_apply]
      cases trial : test m with
      | none =>
        have eq : move ask (l,h) = (m+1,h) := by
          simp [move,not_le.mpr active,show ask ((l+h)/2) = false from yes.trans
            (by rw [trial]; rfl),m]
        have recEq : Budget.search test (n+1) l h w = Budget.search test n (m+1) h w := by
          have no : test ((l+h)/2) = none := trial
          simp [Budget.search,active,no,m]
        rw [eq,recEq]
        exact ih (by unfold m; omega) bound hi
      | some y =>
        have eq : move ask (l,h) = (l,m) := by
          simp [move,not_le.mpr active,show ask ((l+h)/2) = true from yes.trans
            (by rw [trial]; rfl),m]
        have recEq : Budget.search test (n+1) l h w = Budget.search test n l m y := by
          have hit : test ((l+h)/2) = some y := trial
          simp [Budget.search,active,hit,m]
        rw [eq,recEq]
        exact ih low (top.trans bound) trial
    · have stay : move ask (l,h) = (l,h) := by simp [move,Nat.le_of_not_gt active]
      rw [Function.iterate_fixed stay,Budget.search,ite_eq_right active]
      exact hi

theorem verdict {V : Type} (f : ℕ → Option (V → ℕ))
    (correct : ∀ i ≤ H, ask i = (f i).isSome) :
    (select ask H).bind f = Budget.run f H := by
  rw [select,Budget.run,correct H le_rfl]
  cases hi : f H with
  | none => rfl
  | some w =>
    rw [clock]
    exact recover f ask H correct _ (Nat.zero_le H) le_rfl hi
end

/-! Reuse the binary midpoint machine. An empty starting journal makes each call a function of the graph and its current midpoint alone. -/

section
def step (accept : Word → Bool) (x : Word) :=
  let g := items x
  let l := context x
  let h := accum x
  let m := BinarySqrt.middle x
  if ActiveBits.atMost h l then x else
  if accept (pack g m []) then pack g l m else pack g (add m (Nat.bits 1)) h

noncomputable def step_machine {accept : Word → Bool}
    (a : PolyComputes (fun w => [accept w])) : PolyComputes (step accept) :=
  let g := items_computes
  let l := context_computes
  let h := accum_computes
  let m := BinarySqrt.middle_computes
  let test := after (pack_computes g m (const_computes [])) a
  let no := pack_computes g (NatOps.add m (const_computes (Nat.bits 1))) h
  (ActiveBits.atMost_machine h l).cond id_computes (test.cond (pack_computes g l m) no)

def state (g : Word) (p : ℕ × ℕ) := pack g p.1.bits p.2.bits
def askAt (accept : Word → Bool) (g : Word) (n : ℕ) := accept (pack g n.bits [])

theorem step_eq (accept : Word → Bool) (g : Word) (p : ℕ × ℕ) :
    step accept (state g p) = state g (move (askAt accept g) p) := by
  rcases p with ⟨l,h⟩
  have mid : BinarySqrt.middle (pack g l.bits h.bits) = ((l+h)/2).bits := by
    change ((value (context (pack g l.bits h.bits)) + value (accum (pack g l.bits h.bits)))/2).bits = _
    rw [context_pack,accum_pack,value_bits,value_bits]
  by_cases stop : h ≤ l
  · have eq : move (askAt accept g) (l,h) = (l,h) := ite_eq_left stop
    rw [eq]
    simp only [step,state,items_pack,context_pack,accum_pack,ActiveBits.atMost_eq,
      decide_eq_true_eq,ite_eq_left stop]
  have eq : move (askAt accept g) (l,h) =
      if askAt accept g ((l+h)/2) then (l,(l+h)/2) else ((l+h)/2+1,h) :=
    ite_eq_right stop
  rw [eq]
  by_cases yes : askAt accept g ((l+h)/2) = true
  · rw [ite_eq_left yes]
    unfold askAt at yes
    simp only [step,state,items_pack,context_pack,accum_pack,mid,ActiveBits.atMost_eq,
      decide_eq_true_eq,ite_eq_right stop,ite_eq_left yes]
  · rw [ite_eq_right yes]
    unfold askAt at yes
    simp only [step,state,items_pack,context_pack,accum_pack,mid,ActiveBits.atMost_eq,
      decide_eq_true_eq,ite_eq_right stop,ite_eq_right yes,add_eq]

theorem steps (accept : Word → Bool) (g : Word) (H i : ℕ) :
    (step accept)^[i] (state g (0,H)) = state g ((move (askAt accept g))^[i] (0,H)) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,step_eq,Function.iterate_succ_apply']
end

/-! The state with both endpoints equal to the initial upper endpoint is a space bound for every iteration. -/

section
def search (accept : Word → Bool) (g h : Word) :=
  let start := pack g (Nat.bits 0) h
  let room := pack g h h
  let last := BoundedIteration.run (step accept) (pack h room start)
  if accept (pack g h []) then true :: accum last else []

noncomputable def search_machine {accept : Word → Bool}
    (a : PolyComputes (fun w => [accept w])) {u v : Word → Word}
    (g : PolyComputes u) (h : PolyComputes v) :
    PolyComputes (fun x => search accept (u x) (v x)) := by
  let start := pack_computes g (const_computes (Nat.bits 0)) h
  let room := pack_computes g h h
  let last := after (pack_computes h room start)
    (BoundedIteration.run_computes (step_machine a))
  exact (after (pack_computes g h (const_computes [])) a).cond (Compile.prepend true (after last accum_computes)) (const_computes [])

theorem room (accept : Word → Bool) (g : Word) (H i : ℕ) :
    ((step accept)^[i] (state g (0,H))).length ≤ (pack g H.bits H.bits).length := by
  have h := inside (askAt accept g) H i
  have left := Nat.size_le_size (h.1.trans h.2)
  have right := Nat.size_le_size h.2
  rw [steps,state,length_pack,length_pack]
  simp only [Nat.size_eq_bits_len]
  omega

theorem search_eq (accept : Word → Bool) (g : Word) (H : ℕ) :
    search accept g H.bits = timeWord (select (askAt accept g) H) := by
  have loop := BoundedIteration.run_eq (step accept) H.bits (pack g H.bits H.bits)
    (state g (0,H)) (fun i _ => room accept g H i)
  rw [steps] at loop
  have endWord := congrArg accum loop
  simp only [state,accum_pack] at endWord
  unfold search
  dsimp only
  by_cases hi : askAt accept g H = true
  · have yes : accept (pack g H.bits []) = true := hi
    rw [ite_eq_left yes,select,ite_eq_left hi]
    exact congrArg (List.cons true) endWord
  · have no : ¬accept (pack g H.bits []) = true := hi
    rw [ite_eq_right no,select,ite_eq_right hi]
    rfl
end

/-! The graph alone determines the selected budget. Only the selected successful price needs to produce labels. No monotonicity of the trial answers is used. -/

section
theorem uniform_budget (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard],
      G.verts = Finset.univ → 0 < G.verts.card →
      ∃ choice : Option ℕ, run (graph node G) = timeWord choice ∧
        (∀ k, choice = some k → k ≤ Units.hi G) ∧
        choice.bind (VerdictBits.test G b) =
          Budget.run (VerdictBits.test G b) (Units.hi G) := by
  obtain ⟨accept,⟨a⟩,ok⟩ := VerdictBits.uniform_test b hb
  refine ⟨fun g => search accept g (ScaleInput.high g),
    ⟨search_machine a id_computes ScaleInput.high_machine⟩,?_⟩
  intro V ord ft G rel full pos
  let ask := askAt accept (graph node G)
  refine ⟨select ask (Units.hi G),?_,fun _ hit => selected_le hit,?_⟩
  · dsimp only
    rw [ScaleInput.high_eq_graph,search_eq]
  · exact verdict ask (Units.hi G) (VerdictBits.test G b) (fun _ bound => ok full pos bound)
end

end Polylog.Exact.BisectBits
