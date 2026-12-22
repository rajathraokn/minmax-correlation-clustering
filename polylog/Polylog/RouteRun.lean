import Polylog.PageRun

/-! Exponentiate the fixed integer base directly in binary. The unary input to the power machine has length at most one more than the graph level count. -/

namespace Polylog.Exact.RouteBits
open Compile Work Fund Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open BinaryArithmetic (value value_bits)
open ScaleInput (add add_eq prod prod_eq)
open EventBits (digit route)

section
def config (A : Scale) :=
  pack (List.replicate A.L true) A.h.bits (pairBits (A.ν.bits,A.J.bits))

def code (F : Frame) := pack F.U.bits F.a.bits F.m.bits

def sub (x y : Word) := (value x - value y).bits

theorem sub_eq (x y : ℕ) : sub x.bits y.bits = (x-y).bits := by
  rw [sub,value_bits,value_bits]

noncomputable def power (cfg j : Word) :=
  let u := Fill.run Fill.reach j (true :: items cfg)
  NaturalArray.exponentiate (pairBits (u,extractPrefix (accum cfg)))

noncomputable def power_machine {a b : Word → Word} (cfg : PolyComputes a) (j : PolyComputes b) :
    PolyComputes (fun x => power (a x) (b x)) :=
  let u := Fill.run_machine Fill.reach_machine j (Compile.prepend true (after cfg items_computes))
  let m := after (u.pair (first (after cfg accum_computes))) NaturalArray.exponentiate_computes
  m

theorem power_eq (A : Scale) {j : ℕ} (hj : j ≤ A.L+1) :
    power (config A) j.bits = (A.ν^j).bits := by
  have le : j ≤ (true :: List.replicate A.L true).length := by simpa using hj
  rw [power,config,items_pack,accum_pack,extractPrefix_pairBits,Fill.reach_eq _ _ le,
    NaturalArray.exponentiate_pair,List.length_replicate]
end

/-! A branch tag of zero advances the existing schedule. A positive tag resets the remaining depth. Only the level and the zero test affect this transition. -/

section
noncomputable def transition (cfg state d : Word) :=
  let j := extractPrefix d
  let branch := discardPrefix (discardPrefix (discardPrefix d))
  let h := context cfg
  let n := extractPrefix (accum cfg)
  let x := prod (context state) (power cfg j)
  if Agree.test (pairBits (branch,Nat.bits 0)) then
    pack (items state) (prod x n) (sub (accum state) (add j (Nat.bits 1)))
  else
    pack (add h (sub (items state) x)) (prod (Nat.bits 2) h) (discardPrefix (accum cfg))

noncomputable def transition_machine {a b c : Word → Word}
    (cfg : PolyComputes a) (state : PolyComputes b) (d : PolyComputes c) :
    PolyComputes (fun w => transition (a w) (b w) (c w)) :=
  let j := first d
  let branch := second (second (second d))
  let h := after cfg context_computes
  let aux := after cfg accum_computes
  let n := first aux
  let x := NatOps.mul (after state context_computes) (power_machine cfg j)
  let u := after state items_computes
  let old := pack_computes u (NatOps.mul x n) (NatOps.sub (after state accum_computes)
    (NatOps.add j (const_computes (Nat.bits 1))))
  let fresh := pack_computes (NatOps.add h (NatOps.sub u x))
    (NatOps.mul (const_computes (Nat.bits 2)) h) (second aux)
  (after (branch.pair (const_computes (Nat.bits 0))) Agree.machine).cond old fresh

theorem transition_eq {A : Scale} {F : Frame} {d : Digit}
    (v : F.Valid A) (step : Route.Admissible A F d) :
    transition (config A) (code F) (digit d) = code (Route.step A F d) := by
  have le := (step.level.trans v.depth).trans v.params.depth
  have exponent := power_eq A (le.trans (Nat.le_succ _))
  simp only [transition,digit,EventBits.triple,Digit.key,duo,extractPrefix_pairBits,
    discardPrefix_pairBits,exponent,Agree.pair,bits_injection.eq_iff,decide_eq_true_eq]
  simp only [config,code,context_pack,accum_pack,items_pack,extractPrefix_pairBits,
    discardPrefix_pairBits,prod_eq,add_eq,sub_eq,Route.step,Frame.old,Frame.window,
    Frame.x,pow_succ,← mul_assoc]
  split <;> rfl
end

/-! Read the stored digits oldest first, starting with the root frame. At a legal edge the induction hypothesis provides the exact source for the next update. -/

section
def start (cfg : Word) :=
  let n := (items cfg).length.bits
  let h := context cfg
  pack (add h (sub n (Nat.bits 1))) h (discardPrefix (accum cfg))

noncomputable def start_machine : PolyComputes start :=
  let n : PolyComputes (fun x => (items x).length.bits) := by
    simpa only [UnaryResources.lengthBits_eq] using after items_computes UnaryResources.lengthBits_computes
  let h := context_computes
  let u := NatOps.add h (NatOps.sub n (const_computes (Nat.bits 1)))
  pack_computes u h (second accum_computes)

theorem start_eq (A : Scale) : start (config A) = code (Frame.first A) := by
  simp only [start,config,items_pack,context_pack,accum_pack,discardPrefix_pairBits,
    List.length_replicate,sub_eq,add_eq,code,Frame.first]

noncomputable def push (x : Word) := transition (items x) (accum x) (context x)

noncomputable def push_machine : PolyComputes push :=
  transition_machine items_computes accum_computes context_computes

variable {A : Scale} {a : Route}

theorem fold_eq (v : A.Valid) (h : Route.Legal A a) :
    (a.map digit).reverse.foldl (operation push (config A)) (start (config A)) =
      code (Route.frame A a) := by
  induction h with
  | root => exact start_eq A
  | @down a d prior step ih =>
    rw [List.map_cons,List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,
      Route.frame]
    change push (pack (config A) (digit d) (code (Route.frame A a))) = _
    rw [push,items_pack,accum_pack,context_pack]
    exact transition_eq (EventBits.depth_cost v prior).1 step
end

/-! Every prefix of the reverse pass corresponds to a legal suffix of the stored route, even when the requested prefix extends beyond the end. -/

section
variable {A : Scale} {a : Route}

theorem legal_drop (h : Route.Legal A a) (n : ℕ) : Route.Legal A (a.drop n) := by
  induction h generalizing n with
  | root => simpa only [List.drop_nil] using Route.Legal.root (A := A)
  | @down a d prior step ih =>
    cases n with
    | zero => exact .down prior step
    | succ i => exact ih i

theorem code_size {F : Frame} (v : F.Valid A) : (code F).length ≤ 9*A.L+2 := by
  have one := (WordList.Indices.bits_length_le F.U).trans v.bound
  have two := (WordList.Indices.bits_length_le F.a).trans (v.fit.trans v.bound)
  have last := (WordList.Indices.bits_length_le F.m).trans (v.depth.trans v.params.depth)
  rw [code,length_pack]
  omega

theorem prefix_size (v : A.Valid) (h : Route.Legal A a) (i : ℕ) :
    (((a.map digit).reverse.take i).foldl (operation push (config A)) (start (config A))).length ≤
      9*A.L+2 := by
  have sub := legal_drop h (a.length-i)
  rw [List.take_reverse,List.length_map,← List.map_drop,fold_eq v sub]
  exact code_size (EventBits.depth_cost v sub).1
end

/-! The fold budget comes from the unary level count in the configuration. Both logarithms come from the vertex count, for fixed positive accuracy parameter. -/

section
noncomputable def restore (cfg path : Word) :=
  WordList.Fold.run push (12*Polynomial.X+10)
    (pack (WordList.reverse path) cfg (start cfg))

noncomputable def restore_machine {f g : Word → Word} (cfg : PolyComputes f)
    (path : PolyComputes g) : PolyComputes (fun x => restore (f x) (g x)) :=
  let seed := pack_computes (after path WordList.reverse_computes) cfg (after cfg start_machine)
  after seed (WordList.Fold.run_computes push_machine (12*Polynomial.X+10))

theorem restore_eq {A : Scale} {a : Route} (v : A.Valid) (h : Route.Legal A a) :
    restore (config A) (route a) = code (Route.frame A a) := by
  have size : A.L ≤ (config A).length := by
    rw [config,length_pack,List.length_replicate]
    omega
  rw [restore,route,listKey,WordList.reverse_encode,
    WordList.Fold.run_encode _ _ _ _ _ (9*A.L+2) (prefix_size v h)]
  · exact fold_eq v h
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,length_pack]
    omega

noncomputable def setup (b : ℕ) (verticesWord : Word) :=
  let l := Fill.twiceLog 2 verticesWord
  let h := Fill.logWord 2 (true :: l)
  let depth := Fill.twiceLog (2^b) l
  pack l (UnaryResources.lengthBits h) (pairBits ((2^b:ℕ).bits,UnaryResources.lengthBits depth))

noncomputable def setup_machine (b : ℕ) : PolyComputes (setup b) :=
  let l := Fill.twice_machine 2
  let h := after (Compile.prepend true l) (Fill.log_machine 2)
  let j := after l (Fill.twice_machine (2^b))
  pack_computes l (after h UnaryResources.lengthBits_computes)
    ((const_computes ((2^b:ℕ).bits)).pair (after j UnaryResources.lengthBits_computes))

theorem setup_eq (b : ℕ) (hb : 0 < b) (xs : Word) :
    setup b xs = config (chooseScale xs.length b) := by
  have two : 1 < 2^b := one_lt_pow₀ (by decide) hb.ne'
  have l : Fill.twiceLog 2 xs = List.replicate (Graph.level xs.length) true := by
    rw [Fill.twiceLog,Fill.log_eq (by decide : 1 < 2),List.length_append,Graph.level,two_mul]
  simp only [setup,UnaryResources.lengthBits_eq,Fill.twice_eq two,
    Fill.log_eq (by decide : 1 < 2),List.length_replicate,List.length_cons,l,
    config,chooseScale,Scale.h,Scale.J]
end

/-! The supplied route determines the remaining depth. Consequently a single level word suffices for the ticket list of any active level on a successfully prepared page. -/

section
open ScaleInput (node)
open Fund.Sheet

noncomputable def fromGraph (b : ℕ) (g : Word) :=
  setup b (Unary.count (vertices g))

noncomputable def fromGraph_machine (b : ℕ) : PolyComputes (fromGraph b) :=
  let m := after (after vertices_machine Unary.count_machine) (setup_machine b)
  m

theorem fromGraph_eq {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b : ℕ) (hb : 0 < b) :
    fromGraph b (graph node G) = config (chooseScale G.verts.card b) := by
  rw [fromGraph,setup_eq b hb,vertices_eq,setKey,listKey,Unary.count_eq,List.length_replicate,
    List.length_map,Finset.length_sort]

noncomputable def state (b : ℕ) (arg : Word) :=
  let env := items arg
  restore (fromGraph b (items env)) (extractPrefix (accum env))

noncomputable def state_machine (b : ℕ) : PolyComputes (state b) :=
  restore_machine (after (after items_computes items_computes) (fromGraph_machine b))
    (first (after items_computes accum_computes))

noncomputable def tickets (b : ℕ) (arg : Word) :=
  PageBits.emit b arg (accum (state b arg))

noncomputable def tickets_machine (b : ℕ) (hb : 0 < b) : PolyComputes (tickets b) :=
  PageBits.emit_machine b hb id_computes (after (state_machine b) accum_computes)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem state_eq (hb : 0 < b) (L : EventLog V) (j : ℕ) :
    state b (QueryBits.input L u j) = code (u.data.frame (chooseScale G.verts.card b)) := by
  let A := chooseScale G.verts.card b
  have v : (u.data.frame A).Valid A := u.ready.align.params
  simp only [state,QueryBits.input,items_pack,accum_pack,extractPrefix_pairBits,fromGraph_eq G b hb]
  exact restore_eq v.params u.ready.path

theorem tickets_eq {L : EventLog V} {x : RootPoint V} {a : Address V} {M : Page V}
    (full : G.verts = Finset.univ) (valid : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok M) (j : ℕ)
    (live : u.data.active (chooseScale G.verts.card b) r j) :
    tickets b (QueryBits.input L u j) = listKey EmitBits.code (M.ticketsAt j) := by
  have depth : (u.data.frame (chooseScale G.verts.card b)).m = r.m := u.ready.align.rem
  rw [tickets,state_eq valid.positive,code,accum_pack,depth]
  exact PageBits.emit_eq full valid path done j live
end

end Polylog.Exact.RouteBits
