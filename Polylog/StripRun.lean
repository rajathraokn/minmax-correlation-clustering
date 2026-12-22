import Polylog.PadsRun

/-! Shift the two closed endpoints by one after multiplying by 48 times the slot count. All three coefficients are now nonnegative integers. No division or floor is needed in the membership test. -/

namespace Polylog.Exact.StripBits
open Compile Work Fund Anchor Padded
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node node_injective)
open JointBits (scale scale_eq scale_machine mul mul_eq mul_machine)
open ProbeBits (data leQ leQ_eq leQ_machine sieve sieve_machine sieve_eq sieve_set)
open QueryBits (rowAvg rowAvg_machine rowAvg_eq)
open BinaryRational (addWords addWords_pair addWords_computes natWords natWords_bits natWords_computes)
attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

section
def inside (p k : ℕ) (x : ℚ) :=
  let base : ℚ := 6*p+12*k
  let loc : ℚ := 48*p*x+1
  decide (base ≤ loc) && decide (loc ≤ base+14)

theorem inside_iff {p : ℕ} {z : ℚ} (fit : 12*z*p = 1) (k : ℕ) (x : ℚ) :
    inside p k x = decide (InI (1/8) z k x) := by
  have pn : p ≠ 0 := by
    intro eq
    simp [eq] at fit
  have pos : 0 < (48:ℚ)*p := by positivity
  have times : 12*z*p*k = (k:ℚ) := by rw [fit,one_mul]
  have low : 48*(p:ℚ)*(1/8+3*z*k-z/4) = 6*p+12*k-1 := by
    linarith only [times,fit]
  have high : 48*(p:ℚ)*(1/8+3*z*(k+1)+z/4) = 6*p+12*k+13 := by
    linarith only [times,fit]
  apply Bool.eq_iff_iff.mpr
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq,InI]
  refine and_congr ?_ ?_
  · rw [← mul_le_mul_iff_right₀ pos (b := 1/8+3*z*k-z/4) (c := x),low]
    constructor <;> intro h <;> linarith only [h]
  · rw [← mul_le_mul_iff_right₀ pos (b := x) (c := 1/8+3*z*(k+1)+z/4),high]
    constructor <;> intro h <;> linarith only [h]
end

/-! Machine for the two comparisons. A point on a shared boundary may be retained by both strips. -/

section
def plusQ (x y : Word) := addWords (pairBits (x,y))

noncomputable def plusQ_machine {a b : Word → Word} (x : PolyComputes a) (y : PolyComputes b) :
    PolyComputes (fun w => plusQ (a w) (b w)) :=
  after (x.pair y) addWords_computes

def contains (p k x : Word) :=
  let base := plusQ (scale 6 (natWords p)) (scale 12 (natWords k))
  let loc := plusQ (mul (scale 48 (natWords p)) x) (BinaryRational.encode 1)
  leQ base loc && leQ loc (plusQ base (BinaryRational.encode 14))

attribute [local irreducible] leQ plusQ scale mul in
noncomputable def contains_machine {a b d : Word → Word} (p : PolyComputes a)
    (k : PolyComputes b) (x : PolyComputes d) :
    PolyComputes (fun w => [contains (a w) (b w) (d w)]) :=
  let t := after p natWords_computes
  let base := plusQ_machine (scale_machine 6 t) (scale_machine 12 (after k natWords_computes))
  let loc := plusQ_machine (mul_machine (scale_machine 48 t) x) (const_computes (BinaryRational.encode 1))
  let front := leQ_machine base loc
  let back := leQ_machine loc (plusQ_machine base (const_computes (BinaryRational.encode 14)))
  let both := ProbeBits.and_machine front back
  both

theorem contains_eq {p : ℕ} {z : ℚ} (fit : 12*z*p = 1) (k : ℕ) (x : ℚ) :
    contains p.bits k.bits (BinaryRational.encode x) = decide (InI (1/8) z k x) := by
  rw [← inside_iff fit]
  simp only [contains,inside,natWords_bits,scale_eq,mul_eq,plusQ,addWords_pair,leQ_eq]
end

/-! The same ordered domain is tested at each strip. Membership is computed on the projected metric using the mean over the anchor set. -/

section
noncomputable def member (w : Word) :=
  let e := extractPrefix w
  let loc := rowAvg (items e) (context e) (discardPrefix w)
  contains (extractPrefix (accum e)) (discardPrefix (accum e)) loc

attribute [local irreducible] contains rowAvg in
noncomputable def member_machine : PolyComputes (fun w => [member w]) :=
  let e := extractPrefix_computes
  let loc := rowAvg_machine (after e items_computes) (after e context_computes)
    discardPrefix_computes
  let m := contains_machine (first (after e accum_computes)) (second (after e accum_computes)) loc
  m

noncomputable def rowAt (w : Word) :=
  let e := extractPrefix w
  let params := pack (extractPrefix (items e)) (discardPrefix (items e))
    (pairBits (accum e,discardPrefix w))
  sieve member params (context e)

attribute [local irreducible] member sieve in
noncomputable def rowAt_machine : PolyComputes rowAt :=
  let e := extractPrefix_computes
  let ma := after e items_computes
  let params := pack_computes (first ma) (second ma) ((after e accum_computes).pair discardPrefix_computes)
  let m := sieve_machine member_machine params (after e context_computes)
  m

variable {V : Type} [LinearOrder V] [Fintype V] (d : V → V → ℚ) (a X : Finset V)

theorem rowAt_eq {p : ℕ} {z : ℚ} (fit : 12*z*p = 1) (k : ℕ) :
    rowAt (pairBits (pack (pairBits (data node d,setKey node a)) (setKey node X) p.bits,k.bits)) =
      setKey node (PadBits.strip X (fun u => Shared.avg a (d u)) z k) := by
  simp only [rowAt,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,accum_pack]
  refine sieve_set node X (fun u => InI (1/8) z k (Shared.avg a (d u))) ?_
  intro u _
  simp only [member,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,rowAvg_eq node node_injective,contains_eq fit]
end

/-! A unary length supplies the polynomial iteration count. Each slot index is passed to the row routine in binary. -/

section
noncomputable def rows (m a y u : Word) :=
  let p := UnaryResources.lengthBits u
  walk rowAt (pack (pairBits (m,a)) y p) (indices u)

noncomputable def rows_machine {f g h i : Word → Word}
    (m : PolyComputes f) (a : PolyComputes g) (y : PolyComputes h) (u : PolyComputes i) :
    PolyComputes (fun w => rows (f w) (g w) (h w) (i w)) :=
  let p := after u UnaryResources.lengthBits_computes
  walk_machine rowAt_machine (pack_computes (m.pair a) y p) (after u indices_machine)

variable {V : Type} [LinearOrder V] [Fintype V] (d : V → V → ℚ) (a X : Finset V)

theorem rows_eq {p : ℕ} {z : ℚ} (fit : 12*z*p = 1) :
    rows (data node d) (setKey node a) (setKey node X) (List.replicate p true) =
      PadBits.rowsWord ((List.range p).map (PadBits.strip X (fun u => Shared.avg a (d u)) z)) node := by
  rw [rows,UnaryResources.lengthBits_eq,indices_eq,List.length_replicate,PadBits.rowsWord,
    listKey,List.map_map]
  exact walk_eq (List.range p) Nat.bits _ (fun k _ => rowAt_eq d a X fit k)
end

/-! Retain a strip exactly when four times the padding factor times its cardinality is at most the capacity. Equality passes. -/

section
noncomputable def cheap (w : Word) :=
  let t := extractPrefix w
  let h := natWords (extractPrefix t)
  let s := natWords (discardPrefix t)
  leQ (mul (scale 4 h) (card (discardPrefix w))) s

noncomputable def cheap_machine : PolyComputes (fun x => [cheap x]) :=
  let h := after (first extractPrefix_computes) natWords_computes
  let s := after (second extractPrefix_computes) natWords_computes
  leQ_machine (mul_machine (scale_machine 4 h) (after discardPrefix_computes card_machine)) s

variable {V : Type} [LinearOrder V] [Fintype V]

theorem cheap_eq (H s : ℕ) (X : Finset V) :
    cheap (pairBits (pairBits (H.bits,s.bits),setKey node X)) =
      decide (4*H*X.card ≤ s) := by
  simp only [cheap,extractPrefix_pairBits,discardPrefix_pairBits,natWords_bits,
    card_eq,scale_eq,mul_eq,leQ_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  norm_cast

theorem cheap_rows (H s : ℕ) (xs : List (Finset V)) :
    sieve cheap (pairBits (H.bits,s.bits)) (PadBits.rowsWord xs node) =
      PadBits.rowsWord (xs.filter fun t => decide (4*H*t.card ≤ s)) node :=
  sieve_eq (setKey node) xs _ (fun X _ => cheap_eq H s X)
end

/-! The original metric determines the local population. Reuse the same closed comparison as the query compiler. -/

section
open ProbeBits (ball ball_machine ball_eq)

noncomputable def subset (m y z a : Word) :=
  let half := EpochBits.ratio (scale (2^24) z) (BinaryRational.encode 2)
  sieve QueryBits.close (pack m a half) y

noncomputable def subset_machine {f g h i : Word → Word} (m : PolyComputes f)
    (y : PolyComputes g) (z : PolyComputes h) (a : PolyComputes i) :
    PolyComputes (fun w => subset (f w) (g w) (h w) (i w)) :=
  let half := EpochBits.ratio_machine (scale_machine (2^24) z) (const_computes (BinaryRational.encode 2))
  sieve_machine QueryBits.close_machine (pack_computes m a half) y

variable {V : Type} [LinearOrder V] [Fintype V] (F : Scene V)

theorem subset_eq (c : V) :
    subset (data node F.d₀) (setKey node F.Y₀) (BinaryRational.encode F.ρ) (setKey node (F.A c)) =
      setKey node (F.localSet c) := by
  rw [subset,scale_eq,EpochBits.ratio_eq]
  refine sieve_set node F.Y₀ (fun v => Shared.avg (F.A c) (F.d₀ v) ≤ F.radius/2) ?_
  intro v _
  simp only [QueryBits.close,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,rowAvg_eq node node_injective,leQ_eq,Scene.radius]
  rfl
end

/-! Generate all the ordered padding sets for a named pair using the original baseline and the first joint vector. The width is recovered from the count. The caller still supplies the scale words. -/

section
open ProbeBits (ball ball_machine ball_eq matrix matrix_machine)
open Fund.Packed (axes)
open LevelBits (vectorWord)

noncomputable def produce (xs m y z q vec u h s : Word) :=
  let a := ball m y (scale 3 z) (extractPrefix q)
  let restricted := subset m y z a
  let d := matrix xs (WindowBits.project xs q vec)
  sieve cheap (pairBits (h,s)) (rows d a restricted u)

attribute [local irreducible] subset rows WindowBits.project

noncomputable def produce_machine {a b c d e f g i j : Word → Word}
    (xs : PolyComputes a) (m : PolyComputes b) (y : PolyComputes c)
    (z : PolyComputes d) (q : PolyComputes e) (vec : PolyComputes f)
    (u : PolyComputes g) (h : PolyComputes i) (s : PolyComputes j) :
    PolyComputes (fun w =>
      produce (a w) (b w) (c w) (d w) (e w) (f w) (g w) (i w) (j w)) :=
  let cluster := ball_machine m y (scale_machine 3 z) (first q)
  let domain := subset_machine m y z cluster
  let projected := matrix_machine xs (WindowBits.project_machine xs q vec)
  sieve_machine cheap_machine (h.pair s) (rows_machine projected cluster domain u)

variable {V : Type} [LinearOrder V] [Fintype V] (F : Scene V) (T : Table V) (q : V × V)

theorem produce_eq :
    produce (setKey node (Finset.univ : Finset V)) (data node F.d₀) (setKey node F.Y₀)
      (BinaryRational.encode F.ρ) (duo node node q) (vectorWord (axes V) (T.path 0))
      (List.replicate T.slots true) T.H.bits T.s.bits = PadBits.forPair T F q := by
  have center : extractPrefix (duo node node q) = node q.1 := extractPrefix_pairBits _ _
  have cluster : ball (data node F.d₀) (setKey node F.Y₀) (scale 3 (BinaryRational.encode F.ρ))
      (node q.1) = setKey node (F.A q.1) := by
    rw [scale_eq,ball_eq node node_injective]
    rfl
  have value : matrix (setKey node (Finset.univ : Finset V))
      (WindowBits.project (setKey node (Finset.univ : Finset V)) (duo node node q)
        (vectorWord (axes V) (T.path 0))) = data node (T.metric 0 q) := by
    rw [WindowBits.project_eq node node_injective]
    rfl
  simp only [produce,center,cluster,value,subset_eq,rows_eq _ _ _ T.fit,cheap_rows]
  rfl
end

end Polylog.Exact.StripBits
