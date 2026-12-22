import Polylog.RouteRun

/-! The large intermediate exponent stays binary. Only the nonnegative difference is written in unary and its length is at most twice the graph level count. The bound also covers the successor of the last active level. -/

namespace Polylog.Exact.ActiveBits
open Compile Work Fund Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open BinaryArithmetic (value value_bits)
open ScaleInput (add add_eq prod prod_eq)
open EventBits (digit route)
open RouteBits (code config power power_machine power_eq sub sub_eq)

section
def atMost (i k : Word) := decide (value i ≤ value k)

noncomputable def atMost_machine {a b : Word → Word} (i : PolyComputes a) (k : PolyComputes b) :
    PolyComputes (fun x => [atMost (a x) (b x)]) := NatOps.le i k

theorem atMost_eq (i k : ℕ) : atMost i.bits k.bits = decide (i ≤ k) := by
  rw [atMost,value_bits,value_bits]

noncomputable def amount (cfg f j : Word) :=
  let x := prod (context f) (power cfg j)
  let cap := items cfg ++ items cfg
  let e := Fill.run Fill.reach (sub (items f) x) cap
  if atMost x (items f) then NaturalArray.exponentiate (pairBits (e,Nat.bits 2)) else Nat.bits 0

noncomputable def amount_machine {a b d : Word → Word} (cfg : PolyComputes a)
    (f : PolyComputes b) (j : PolyComputes d) :
    PolyComputes (fun w => amount (a w) (b w) (d w)) :=
  let x := NatOps.mul (after f context_computes) (power_machine cfg j)
  let u := after f items_computes
  let l := after cfg items_computes
  let e := Fill.run_machine Fill.reach_machine (NatOps.sub u x) (l.append l)
  (atMost_machine x u).cond (after (e.pair (const_computes (Nat.bits 2)))
    NaturalArray.exponentiate_computes) (const_computes (Nat.bits 0))

theorem amount_eq {A : Scale} {F : Frame} (v : F.Valid A) {j : ℕ} (hj : j ≤ A.L+1) :
    amount (config A) (code F) j.bits = (F.s A j).bits := by
  have cap : F.U-F.a*A.ν^j ≤ (items (config A) ++ items (config A)).length := by
    rw [config,items_pack,List.length_append,List.length_replicate,← two_mul]
    exact (Nat.sub_le ..).trans v.bound
  simp only [amount,RouteBits.code,context_pack,items_pack,power_eq A hj,prod_eq,atMost_eq,sub_eq,
    Fill.reach_eq _ _ cap,NaturalArray.exponentiate_pair,List.length_replicate,
    decide_eq_true_eq,Frame.s,Radius.cap]
  split <;> rfl
end

/-! Use the sign of the capacity without constructing the capacity itself. Enumerating all remaining levels preserves their original order. -/

section
noncomputable def live (w : Word) :=
  let cfg := extractPrefix (extractPrefix w)
  let f := discardPrefix (extractPrefix w)
  let j := discardPrefix w
  atMost (prod (context f) (power cfg j)) (items f)

noncomputable def live_machine : PolyComputes (fun w => [live w]) :=
  let cfg := first extractPrefix_computes
  let f := second extractPrefix_computes
  atMost_machine (NatOps.mul (after f context_computes) (power_machine cfg discardPrefix_computes))
    (after f items_computes)

noncomputable def levels (cfg f : Word) :=
  let depth := Fill.run Fill.reach (accum f) (items cfg)
  ProbeBits.sieve live (pairBits (cfg,f)) (indices (true :: depth))

noncomputable def levels_machine {a b : Word → Word} (cfg : PolyComputes a) (f : PolyComputes b) :
    PolyComputes (fun w => levels (a w) (b w)) :=
  let depth := Fill.run_machine Fill.reach_machine (after f accum_computes) (after cfg items_computes)
  ProbeBits.sieve_machine live_machine (cfg.pair f) (after (prepend true depth) indices_machine)

theorem levels_eq {A : Scale} {F : Frame} (v : F.Valid A) :
    levels (config A) (code F) = listKey Nat.bits
      ((List.range (F.m+1)).filter (fun j => decide (j ≤ F.m ∧ 0 < F.s A j))) := by
  have depth : F.m ≤ A.L := v.depth.trans v.params.depth
  have len : F.m ≤ (items (config A)).length := by
    rw [config,items_pack,List.length_replicate]
    exact depth
  have counter : accum (code F) = F.m.bits := accum_pack ..
  rw [levels,counter,Fill.reach_eq _ _ len]
  dsimp only
  rw [indices_eq,List.length_cons,List.length_replicate]
  refine ProbeBits.sieve_eq Nat.bits (List.range (F.m+1)) _ ?_
  intro j hj
  have h := Nat.le_of_lt_succ (List.mem_range.mp hj)
  have bound := (h.trans depth).trans (Nat.le_succ _)
  simp only [live,extractPrefix_pairBits,discardPrefix_pairBits,power_eq A bound,RouteBits.code,
    items_pack,context_pack,prod_eq,atMost_eq,Frame.pos_iff,Frame.x,h,true_and]
end

/-! Enumerate all active levels from the graph and route alone. At a live level both capacities needed for the query word are within the bounded exponent computation. -/

section
open ScaleInput (node)

noncomputable def schedule (b : ℕ) (g path : Word) :=
  let cfg := RouteBits.fromGraph b g
  levels cfg (RouteBits.restore cfg path)

noncomputable def schedule_machine (b : ℕ) {f h : Word → Word}
    (g : PolyComputes f) (path : PolyComputes h) :
    PolyComputes (fun x => schedule b (f x) (h x)) :=
  let cfg := after g (RouteBits.fromGraph_machine b)
  levels_machine cfg (RouteBits.restore_machine cfg path)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem schedule_eq (hb : 0 < b) :
    schedule b (graph node G) (EventBits.route u.data.route) =
      listKey Nat.bits ((u.data.schedule (chooseScale G.verts.card b) r).levels r) := by
  let A := chooseScale G.verts.card b
  let F := u.data.frame A
  have v : F.Valid A := u.ready.align.params
  have depth : F.m = r.m := u.ready.align.rem
  rw [schedule,RouteBits.fromGraph_eq G b hb]
  dsimp only
  rw [RouteBits.restore_eq v.params u.ready.path]
  change levels (config A) (code F) = _
  rw [levels_eq v,depth]
  rfl

theorem quota_pair {A : Scale} {F : Frame} (v : F.Valid A) {j : ℕ} (hj : j ≤ F.m) :
    (amount (config A) (code F) j.bits,amount (config A) (code F) (ScaleInput.add j.bits (Nat.bits 1))) =
      ((F.s A j).bits,(F.s A (j+1)).bits) := by
  have le := (hj.trans v.depth).trans v.params.depth
  rw [add_eq,amount_eq v (le.trans (Nat.le_succ _)),amount_eq v (Nat.succ_le_succ le)]
end

end Polylog.Exact.ActiveBits
