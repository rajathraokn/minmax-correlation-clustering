import Polylog.SupplyRun

/-! A filter tests only the supplied entries. Its word program has no requirement on absent elements or invalid encodings. -/

namespace Polylog.Exact.ProbeBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
attribute [local irreducible] WordList.mapWith
open WordList.Fold
open Work Fund
open ScaleInput (node node_injective)
open JointBits (metric readPair readPair_machine metric_eq scale scale_eq scale_machine)
open BinaryRational (leWords leWords_computes leWords_pair)

section
def leQ (x y : Word) := (leWords (pairBits (x,y))).head?.getD false

noncomputable def leQ_machine {a b : Word → Word} (x : PolyComputes a) (y : PolyComputes b) :
    PolyComputes (fun w => [leQ (a w) (b w)]) :=
  let m := after (after (x.pair y) leWords_computes) head_computes
  m

theorem leQ_eq (x y : ℚ) :
    leQ (BinaryRational.encode x) (BinaryRational.encode y) = decide (x ≤ y) := by
  rw [leQ,leWords_pair]
  rfl

def gate (f : Word → Bool) (x : Word) :=
  if f x then WordList.cons (discardPrefix x) [] else []

noncomputable def gate_machine {f : Word → Bool}
    (m : PolyComputes (fun x => [f x])) : PolyComputes (gate f) :=
  m.cond (WordList.cons_computes discardPrefix_computes (const_computes []))
    (const_computes [])

noncomputable def sieve (f : Word → Bool) (env xs : Word) :=
  collect (gate f) env xs

noncomputable def sieve_machine {f : Word → Bool} {a b : Word → Word}
    (m : PolyComputes (fun x => [f x])) (env : PolyComputes a) (xs : PolyComputes b) :
    PolyComputes (fun w => sieve f (a w) (b w)) :=
  collect_machine (gate_machine m) env xs

theorem sieve_eq {V : Type} {f : Word → Bool} {env : Word}
    (c : V → Word) (xs : List V) (p : V → Bool)
    (ok : ∀ v ∈ xs, f (pairBits (env,c v)) = p v) :
    sieve f env (listKey c xs) = listKey c (xs.filter p) := by
  have e := collect_eq (f := gate f) (c := env) xs c c
    (fun v => if p v then [v] else []) (by
      intro v hv
      rw [gate,discardPrefix_pairBits,ok v hv]
      split <;> rfl)
  rw [MarkBits.flat_filter] at e
  exact e
end

/-! The order of a filtered domain is inherited from the input. Matrix rows have the full vertex order, including vertices outside the domain. -/

section
variable {V : Type} [LinearOrder V] (c : V → Word) (s : Finset V)

theorem sort_filter (p : V → Prop) [DecidablePred p] :
    s.sort.filter (fun v => decide (p v)) = (s.filter p).sort := by
  let l := s.sort.filter (fun v => decide (p v))
  have sub : l.SortedLT := ((Finset.sortedLT_sort s).pairwise.filter _).sortedLT
  have e : l.toFinset = s.filter p := by
    ext v
    simp [l]
  exact sub.sort_toFinset.symm.trans (congrArg (fun t : Finset V => t.sort) e)

theorem sieve_set {f : Word → Bool} {env : Word} (p : V → Prop) [DecidablePred p]
    (ok : ∀ v ∈ s, f (pairBits (env,c v)) = decide (p v)) :
    sieve f env (setKey c s) = setKey c (s.filter p) := by
  unfold setKey
  rw [← sort_filter]
  exact sieve_eq _ _ _ (fun v h => ok v ((Finset.mem_sort ..).mp h))

noncomputable def matrix (vs d : Word) := pairBits (cross vs vs,d)

noncomputable def matrix_machine {a b : Word → Word} (vs : PolyComputes a) (d : PolyComputes b) :
    PolyComputes (fun x => matrix (a x) (b x)) :=
  (cross_machine vs vs).pair d

noncomputable def distance (m u v : Word) :=
  readPair (extractPrefix m) (discardPrefix m) (pairBits (u,v))

noncomputable def distance_machine {a b d : Word → Word}
    (m : PolyComputes a) (u : PolyComputes b) (v : PolyComputes d) :
    PolyComputes (fun x => distance (a x) (b x) (d x)) :=
  readPair_machine (first m) (second m) (u.pair v)

variable [Fintype V] (hc : Function.Injective c)
include hc

theorem distance_eq (d : V → V → ℚ) (u v : V) :
    distance (matrix (setKey c Finset.univ) (metric d)) (c u) (c v) =
      BinaryRational.encode (d u v) := by
  rw [distance,matrix,extractPrefix_pairBits,discardPrefix_pairBits,metric_eq c hc]
end

/-! A closed ball is a filter of the baseline domain. Its cardinality is computed from its ordered vertex list, so no extra table of sizes is required. -/

section
noncomputable def inside (x : Word) :=
  let env := extractPrefix x
  leQ (distance (items env) (context env) (discardPrefix x)) (accum env)

noncomputable def inside_machine : PolyComputes (fun x => [inside x]) :=
  let env := extractPrefix_computes
  leQ_machine (distance_machine (after env items_computes) (after env context_computes)
    discardPrefix_computes) (after env accum_computes)

noncomputable def ball (m y r u : Word) := sieve inside (pack m u r) y

noncomputable def ball_machine {a b d e : Word → Word}
    (m : PolyComputes a) (y : PolyComputes b) (r : PolyComputes d) (u : PolyComputes e) :
    PolyComputes (fun x => ball (a x) (b x) (d x) (e x)) :=
  sieve_machine inside_machine (pack_computes m u r) y

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)
    (hc : Function.Injective c) (d : V → V → ℚ) (Y : Finset V) (r : ℚ)

noncomputable def data := matrix (setKey c Finset.univ) (metric d)

include hc

theorem ball_eq (u : V) :
    ball (data c d) (setKey c Y) (BinaryRational.encode r) (c u) =
      setKey c (Anchor.ball Y d r u) := by
  refine sieve_set c Y (fun v => d u v ≤ r) (fun v _ => ?_)
  simp only [inside,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,data,distance_eq c hc,leQ_eq]

noncomputable def qualifies (m y r h u : Word) := leQ h (card (ball m y r u))

noncomputable def qualifies_machine {a b d e g : Word → Word}
    (m : PolyComputes a) (y : PolyComputes b) (r : PolyComputes d)
    (h : PolyComputes e) (u : PolyComputes g) :
    PolyComputes (fun x => [qualifies (a x) (b x) (d x) (e x) (g x)]) :=
  leQ_machine h (after (ball_machine m y r u) card_machine)

theorem qualifies_eq (h : ℕ) (u : V) :
    qualifies (data c d) (setKey c Y) (BinaryRational.encode r)
        (BinaryRational.encode h) (c u) = Anchor.eligible Y d r h u := by
  rw [qualifies,ball_eq c hc,card_eq,leQ_eq,Anchor.eligible]
  simp
end

/-! When accepting a new center, test the distance from each previously chosen center to it. No symmetry is needed for this scan. -/

section
noncomputable def blocks (x : Word) :=
  let env := extractPrefix x
  leQ (distance (items env) (discardPrefix x) (context env)) (accum env)

noncomputable def blocks_machine : PolyComputes (fun x => [blocks x]) :=
  let env := extractPrefix_computes
  leQ_machine (distance_machine (after env items_computes) discardPrefix_computes
    (after env context_computes)) (after env accum_computes)

noncomputable def clearOf (m u r xs : Word) :=
  decide (WordList.Find.run blocks (pairBits (pack m u r,xs)) = [])

noncomputable def clearOf_machine {a b d e : Word → Word}
    (m : PolyComputes a) (u : PolyComputes b) (r : PolyComputes d) (xs : PolyComputes e) :
    PolyComputes (fun x => [clearOf (a x) (b x) (d x) (e x)]) :=
  let p := after ((pack_computes m u r).pair xs) (WordList.Find.run_computes blocks_machine)
  let q := after p isEmpty_computes
  q

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)
    (hc : Function.Injective c) (d : V → V → ℚ) (r : ℚ) (u : V)
include hc

theorem clearOf_eq (l : List V) :
    clearOf (data c d) (c u) (BinaryRational.encode r) (listKey c l) =
      l.all (fun w => decide (r < d w u)) := by
  have none (o : Option Word) : WordList.Find.optionEncode o = [] ↔ o = none := by
    cases o <;> simp [WordList.Find.optionEncode]
  apply Bool.eq_iff_iff.mpr
  rw [clearOf,decide_eq_true_eq,listKey,WordList.Find.run_encode,none,List.find?_eq_none,
    List.all_eq_true]
  constructor
  · intro test w hw
    have e := test (c w) (List.mem_map.mpr ⟨w,hw,rfl⟩)
    simp only [blocks,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
      accum_pack,data,distance_eq c hc,leQ_eq] at e
    simpa using e
  · intro yes x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    simp only [blocks,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
      accum_pack,data,distance_eq c hc,leQ_eq]
    simpa using yes w hw
end

/-! The accumulator holds the accepted vertices in reverse order. A candidate is admitted exactly if its closed ball is large enough and no earlier center blocks it. -/

section
noncomputable def and_machine {p q : Word → Bool}
    (m : PolyComputes (fun x => [p x])) (n : PolyComputes (fun x => [q x])) :
    PolyComputes (fun x => [p x && q x]) := by
  have e : (fun x => [p x && q x]) = (fun x => if p x then [q x] else [false]) := by
    funext x
    cases p x <;> rfl
  rw [e]
  exact m.cond n (const_computes [false])

noncomputable def allow (e u l : Word) :=
  let m := items e
  let r := extractPrefix (accum e)
  let h := discardPrefix (accum e)
  qualifies m (context e) r h u && clearOf m u (scale 2 r) l

noncomputable def allow_machine {a b d : Word → Word}
    (env : PolyComputes a) (u : PolyComputes b) (xs : PolyComputes d) :
    PolyComputes (fun x => [allow (a x) (b x) (d x)]) := by
  let m := after env items_computes
  let r := first (after env accum_computes)
  let h := second (after env accum_computes)
  let firstTest := qualifies_machine m (after env context_computes) r h u
  let secondTest := clearOf_machine m u (scale_machine 2 r) xs
  exact and_machine firstTest secondTest

noncomputable def push (x : Word) :=
  if allow (items x) (context x) (accum x)
    then WordList.cons (context x) (accum x) else accum x

noncomputable def push_machine : PolyComputes push :=
  (allow_machine items_computes context_computes accum_computes).cond
    (WordList.cons_computes context_computes accum_computes) accum_computes

theorem push_eq (e a u : Word) :
    operation push e a u = if allow e u a then WordList.cons u a else a := by
  change push (pack e u a) = _
  simp only [push,items_pack,context_pack,accum_pack]
end

/-! An accepted vertex adds exactly its encoded list entry. Every prefix accumulator therefore fits in the original encoded list. -/

section
theorem scale_bound (e a : Word) (xs : List Word) :
    (xs.foldl (operation push e) a).length ≤ a.length + (WordList.encode xs).length := by
  induction xs generalizing a with
  | nil => simp
  | cons w xs ih =>
    rw [List.foldl_cons,push_eq,WordList.encode,WordList.length_cons]
    refine (ih _).trans ?_
    split
    · rw [WordList.length_cons]
      omega
    · omega

noncomputable def collectGreedy (e l : Word) :=
  WordList.Fold.run push (2*Polynomial.X) (pack l e [])

noncomputable def collectGreedy_machine {a b : Word → Word}
    (e : PolyComputes a) (l : PolyComputes b) :
    PolyComputes (fun x => collectGreedy (a x) (b x)) :=
  let m := after (pack_computes l e (const_computes []))
    (WordList.Fold.run_computes push_machine (2*Polynomial.X))
  m

theorem collectGreedy_eq (e : Word) (xs : List Word) :
    collectGreedy e (WordList.encode xs) = xs.foldl (operation push e) [] := by
  rw [collectGreedy,WordList.Fold.run_encode _ _ _ _ _ (WordList.encode xs).length]
  · intro j
    have le := scale_bound e [] (xs.take j)
    simpa only [List.length_nil,zero_add] using
      le.trans (Nat.add_le_add_left (WordList.length_encode_take xs j) 0)
  · simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,length_pack,List.length_nil]
    omega
end

/-! All accepted centers remain in the baseline domain. The padded and original distances agree on every comparison the fold can make. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (hc : Function.Injective c)
    (d : V → V → ℚ) (Y : Finset V) (r : ℚ) (h : ℕ)

noncomputable def spec :=
  pack (data c d) (setKey c Y) (pairBits (BinaryRational.encode r,BinaryRational.encode h))

include hc

theorem allow_eq (u : V) (hu : u ∈ Y) (l : List V) (hl : ∀ w ∈ l, w ∈ Y) :
    allow (spec c d Y r h) (c u) (listKey c l) =
      (Anchor.eligible Y d r h u && l.all fun w => decide (2*r < Anchor.padded Y d w u)) := by
  simp only [allow,spec,items_pack,context_pack,accum_pack,extractPrefix_pairBits,
    discardPrefix_pairBits,qualifies_eq c hc,scale_eq,clearOf_eq c hc]
  have e : l.all (fun w => decide (2*r < d w u)) =
      l.all (fun w => decide (2*r < Anchor.padded Y d w u)) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true,List.all_eq_true]
    exact forall_congr' fun w => forall_congr' fun hw => by simp [Anchor.padded,hl w hw,hu]
  rw [e]

theorem fold_eq (vs : List V) (hv : ∀ v ∈ vs, v ∈ Y) (l : List V) (hl : ∀ v ∈ l, v ∈ Y) :
    (vs.map c).foldl (operation push (spec c d Y r h)) (listKey c l) =
      listKey c (Anchor.pack (Anchor.padded Y d) (2*r) (Anchor.eligible Y d r h) l vs) := by
  induction vs generalizing l with
  | nil => rfl
  | cons v vs ih =>
    have mem := hv v List.mem_cons_self
    have rest : ∀ u ∈ vs, u ∈ Y := fun u hu => hv u (List.mem_cons_of_mem _ hu)
    rw [List.map_cons,List.foldl_cons,push_eq,allow_eq c hc d Y r h v mem l hl,Anchor.pack]
    split
    · exact ih rest (v::l) (by
        intro u hu
        rcases List.mem_cons.mp hu with rfl|old
        · exact mem
        · exact hl u old)
    · exact ih rest l hl
end

/-! Reversing the accumulator once produces the canonical center order. The proof uses only that the scan preserves a subsequence of the original sorted list. -/

section
variable {V : Type} (d : V → V → ℚ) (r : ℚ)

theorem pack_order (e : V → Bool) (a l : List V) :
    ∃ ys, ys.Sublist l ∧ (Anchor.pack d r e a l).reverse = a.reverse ++ ys := by
  induction l generalizing a with
  | nil => exact ⟨[],.slnil,by simp [Anchor.pack]⟩
  | cons v l ih =>
    rw [Anchor.pack]
    split
    · obtain ⟨ys,sub,eq⟩ := ih (v::a)
      exact ⟨v::ys,.cons_cons v sub,by rw [eq]; simp⟩
    · obtain ⟨ys,sub,eq⟩ := ih a
      exact ⟨ys,.cons v sub,eq⟩

theorem canonical [LinearOrder V] (e : V → Bool) (Y : Finset V) :
    (Anchor.greedyPack d r e Y.sort).reverse = (Anchor.greedyPack d r e Y.sort).toFinset.sort := by
  obtain ⟨ys,sub,eq⟩ := pack_order d r e [] (Y.sort (· ≤ ·))
  rw [List.reverse_nil,List.nil_append] at eq
  have asc : ys.SortedLT :=
    (List.Pairwise.sublist sub (Finset.sortedLT_sort Y).pairwise).sortedLT
  unfold Anchor.greedyPack
  rw [← List.toFinset_reverse,eq]
  exact asc.sort_toFinset.symm
end

/-! The centers algorithm takes a full matrix, a canonical domain, a rational radius and a minimum cardinality. Empty domains and repeated candidate distances need no special case. -/

section
noncomputable def centers (m y r h : Word) :=
  WordList.reverse (collectGreedy (pack m y (pairBits (r,h))) y)

noncomputable def centers_machine {a b d e : Word → Word}
    (m : PolyComputes a) (y : PolyComputes b) (r : PolyComputes d) (h : PolyComputes e) :
    PolyComputes (fun x => centers (a x) (b x) (d x) (e x)) :=
  let v := collectGreedy_machine (pack_computes m y (r.pair h)) y
  let p := after v WordList.reverse_computes
  p

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (hc : Function.Injective c)
    (d : V → V → ℚ) (Y : Finset V) (r : ℚ) (h : ℕ)
include hc

theorem centers_eq :
    centers (data c d) (setKey c Y) (BinaryRational.encode r) (BinaryRational.encode h) =
      setKey c (Anchor.centers Y d r h Y.sort) := by
  let l := Anchor.greedyPack (Anchor.padded Y d) (2*r) (Anchor.eligible Y d r h) Y.sort
  have done : collectGreedy (spec c d Y r h) (setKey c Y) = listKey c l := by
    unfold setKey listKey
    rw [collectGreedy_eq]
    exact fold_eq c hc d Y r h (Y.sort (· ≤ ·)) (fun v hv => (Finset.mem_sort ..).mp hv)
      [] (by simp)
  have rev : l.reverse = l.toFinset.sort := canonical _ _ _ _
  change WordList.reverse (collectGreedy (spec c d Y r h) (setKey c Y)) = setKey c l.toFinset
  rw [done,listKey,WordList.reverse_encode,← List.map_reverse,rev]
  rfl
end

/-! At a scheduled scene the candidate order is built into the first tape domain. The eligibility cutoff is the same dyadic threshold used by the epoch logic. -/

section
noncomputable def anchors (m y raw : Word) :=
  centers m y (scale 3 (context raw)) (items (TrackBits.makeParams raw))

noncomputable def anchors_machine {a b d : Word → Word}
    (m : PolyComputes a) (y : PolyComputes b) (raw : PolyComputes d) :
    PolyComputes (fun x => anchors (a x) (b x) (d x)) :=
  centers_machine m y (scale_machine 3 (after raw context_computes))
    (after (after raw TrackBits.makeParams_machine) items_computes)

noncomputable def locate (xs raw prior : Word) :=
  anchors (matrix xs (SupplyBits.firstData prior)) (LevelBits.initial (context prior)) raw

noncomputable def locate_machine {a b d : Word → Word}
    (xs : PolyComputes a) (raw : PolyComputes b) (prior : PolyComputes d) :
    PolyComputes (fun x => locate (a x) (b x) (d x)) :=
  anchors_machine (matrix_machine xs (after prior SupplyBits.firstData_machine))
    (after (after prior context_computes) LevelBits.initial_machine) raw

variable {V : Type} [LinearOrder V] [Fintype V] (D : Sheet V) (A : Scale)
    (r : Request V) (j : ℕ)

theorem locate_eq :
    locate (setKey node (Finset.univ : Finset V)) (SupplyBits.config D A r j)
      (SupplyBits.view D A r j) = setKey node ((D.schedule A r).scene r j).anchors := by
  let F := (D.schedule A r).scene r j
  rw [locate,SupplyBits.firstData_eq,SupplyBits.firstDomain_eq,anchors,SupplyBits.config,
    TrackBits.makeParams_eq,TrackBits.settings,items_pack,TrackBits.rawParams,
    context_pack,scale_eq]
  exact centers_eq node node_injective F.d₀ F.Y₀ (3*F.ρ) (Quota.threshold ((D.frame A).s A (j+1)))
end

end Polylog.Exact.ProbeBits
