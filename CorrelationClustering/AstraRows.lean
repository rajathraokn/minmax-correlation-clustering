import CorrelationClustering.AstraFinite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators

/-! A sparse LP with integer coefficients. Lists retain repeated columns,
including when some of the vertices of a triangle coincide. -/
namespace CorrelationClustering.Astra.LP
variable {V : Type*}

abbrev Col (V : Type*) := History V × V × V × V × V

structure Row (V : Type*) where
  terms : List (ℤ × Col V)
  bound : ℤ
  deriving DecidableEq

def check (w : Col V → ℚ) (rows : List (Row V)) : Bool :=
  rows.all fun row => decide ((row.terms.map fun t => (t.1 : ℚ) * w t.2).sum ≤ row.bound)

def Holds (w : Col V → ℝ) (rows : List (Row V)) : Prop :=
  ∀ row ∈ rows, (row.terms.map fun t => (t.1 : ℝ) * w t.2).sum ≤ row.bound

theorem check_iff (w : Col V → ℚ) (rows : List (Row V)) :
    check w rows = true ↔ Holds (fun c => w c) rows := by
  simp only [check,List.all_eq_true,decide_eq_true_eq,Holds]
  apply forall_congr'
  intro row
  apply forall_congr'
  intro _
  rw [← Rat.cast_le (K := ℝ)]
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_mul,Rat.cast_intCast]

@[simp] theorem holds_flat {T : Type*} (w : Col V → ℝ) (f : T → List (Row V)) (ts : List T) :
    Holds w (ts.flatMap f) ↔ ∀ t ∈ ts, Holds w (f t) := by
  simp only [Holds,List.mem_flatMap]
  constructor
  · exact fun h t ht row hr => h row ⟨t,ht,hr⟩
  · rintro h row ⟨t,ht,hr⟩
    exact h t ht row hr

@[simp] theorem holds_append (w : Col V → ℝ) (a b : List (Row V)) :
    Holds w (a ++ b) ↔ Holds w a ∧ Holds w b := by
  simp [Holds,or_imp,forall_and]

/-- Enumerate both orientations of unordered pairs. Repetition only
duplicates constraints. No sorting or choice of representatives is needed. -/
def words (vs : List V) : ℕ → List (History V)
  | 0 => [[]]
  | r+1 =>
    let tail := words vs r
    [] :: vs.flatMap fun a => vs.flatMap fun b => tail.map (s(a,b) :: ·)

theorem words_spec {vs : List V} (all : ∀ a, a ∈ vs) (r : ℕ) (h : History V) :
    h ∈ words vs r ↔ h.length ≤ r := by
  induction r generalizing h with
  | zero => simp [words]
  | succ r ih =>
    cases h with
    | nil => simp [words]
    | cons e h =>
      induction e using Sym2.ind with
      | h a b =>
        simp only [words,List.mem_cons,List.mem_flatMap,List.mem_map,List.cons.injEq,
          List.cons_ne_nil,false_or,List.length_cons,Nat.succ_le_succ_iff]
        constructor
        · rintro ⟨_,_,_,_,t,ht,_,rfl⟩
          exact (ih t).mp ht
        · exact fun hh => ⟨a,all a,b,all b,h,(ih h).mpr hh,rfl,rfl⟩

/-- All columns for a bounded-depth problem. -/
def columns (vs : List V) (r : ℕ) : List (Col V) :=
  (words vs r).flatMap fun h => vs.flatMap fun a => vs.flatMap fun b =>
    vs.flatMap fun c => vs.map fun d => (h,a,b,c,d)

theorem columns_spec {vs : List V} (all : ∀ a, a ∈ vs) (r : ℕ) (col : Col V) :
    col ∈ columns vs r ↔ col.1.length ≤ r := by
  obtain ⟨h,a,b,c,d⟩ := col
  simp [columns,words_spec all,all]

def geometry (vs : List V) (h : History V) (a b c d : V) : List (Row V) :=
  [⟨[(-1,h,a,b,c,d)],0⟩,
   ⟨[(1,h,a,b,c,d),(-1,h,c,d,a,b)],0⟩,
   ⟨[(1,h,a,b,c,d),(-1,h,b,a,c,d)],0⟩,
   ⟨[(1,h,a,a,c,d)],0⟩,
   ⟨[(1,h,a,b,c,d),(-1,h,a,b,a,b)],0⟩] ++
    vs.map fun z => ⟨[(1,h,a,b,c,d),(-1,h,a,z,c,d),(-1,h,z,b,c,d)],0⟩

def Geom (w : Col V → ℝ) (h : History V) : Prop :=
  ∀ a b c d, 0 ≤ w (h,a,b,c,d) ∧
    w (h,a,b,c,d) ≤ w (h,c,d,a,b) ∧ w (h,a,b,c,d) ≤ w (h,b,a,c,d) ∧
    w (h,a,a,c,d) ≤ 0 ∧ w (h,a,b,c,d) ≤ w (h,a,b,a,b) ∧
    ∀ z, w (h,a,b,c,d) ≤ w (h,a,z,c,d) + w (h,z,b,c,d)

theorem geometry_iff (w : Col V → ℝ) {vs : List V} (all : ∀ x, x ∈ vs) (h : History V) :
    (∀ a b c d, Holds w (geometry vs h a b c d)) ↔ Geom w h := by
  have tri (x y z : ℝ) : x + (-y - z) ≤ 0 ↔ x ≤ y + z := by constructor <;> intro <;> linarith
  simp [geometry,Holds,Geom,all,← sub_eq_add_neg,sub_nonpos,tri]

def Geom.law {w : Col V → ℝ} {h : History V} (p : Geom w h) : JointSep V where
  S a b c d := w (h,a,b,c,d)
  nonneg a b c d := (p a b c d).1
  swap a b c d := le_antisymm (p a b c d).2.1 (p c d a b).2.1
  symm a b c d := le_antisymm (p a b c d).2.2.1 (p b a c d).2.2.1
  self_zero a c d := le_antisymm (p a a c d).2.2.2.1 (p a a c d).1
  tri a b c x y := (p a c x y).2.2.2.2.2 b
  le_sep a b c d := (p a b c d).2.2.2.2.1

variable [DecidableEq V]

def neighbors (vs : List V) (N : Finset V) := vs.filter (fun y => decide (y ∈ N))

theorem neighbor_sum {vs : List V} (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (N : Finset V) (f : V → ℝ) : ((neighbors vs N).map f).sum = ∑ y ∈ N, f y := by
  have eq : (neighbors vs N).toFinset = N := by ext; simp [neighbors,all]
  have clean : (neighbors vs N).Nodup := nd.filter _
  rw [← List.sum_toFinset f clean,eq]

def advance (vs : List V) (pos : V → Finset V) (B : ℕ) (h : History V)
    (a b x y : V) : List (Row V) :=
  [⟨[(1,s(a,b)::h,x,y,x,y),(-1,h,x,y,a,b)],0⟩,
   ⟨[(1,h,x,y,a,b),(-1,s(a,b)::h,x,y,x,y)],0⟩,
   ⟨(-(B : ℤ),h,a,b,a,b) :: (neighbors vs (pos x)).map (fun v => (1,h,x,v,a,b)),0⟩]

theorem advance_iff (w : Col V → ℝ) {vs : List V} (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (pos : V → Finset V) (B : ℕ) (h : History V) (a b x y : V) :
    Holds w (advance vs pos B h a b x y) ↔
    w (s(a,b)::h,x,y,x,y) = w (h,x,y,a,b) ∧
    ∑ v ∈ pos x, w (h,x,v,a,b) ≤ B * w (h,a,b,a,b) := by
  have charge (a b : ℝ) : -a + b ≤ 0 ↔ b ≤ a := by constructor <;> intro <;> linarith
  simp [advance,Holds,Function.comp_def,neighbor_sum all nd,← sub_eq_add_neg,sub_nonpos,
    ← and_assoc,le_antisymm_iff,charge]

def top (vs : List V) (pos neg : V → Finset V) (B : ℕ) (x : V) : List (Row V) :=
  [⟨(neighbors vs (pos x)).map (fun y => (1,[],x,y,x,y)),B⟩,
   ⟨(neighbors vs (neg x)).map (fun y => (-1,[],x,y,x,y)),(B : ℤ) - (neg x).card⟩] ++
    vs.map fun y => ⟨[(1,[],x,y,x,y)],1⟩

theorem top_iff (w : Col V → ℝ) {vs : List V} (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (pos neg : V → Finset V) (B : ℕ) (x : V) :
    Holds w (top vs pos neg B x) ↔
    (∑ y ∈ pos x, w ([],x,y,x,y)) ≤ B ∧
    (∑ y ∈ neg x, (1 - w ([],x,y,x,y))) ≤ B ∧ ∀ y, w ([],x,y,x,y) ≤ 1 := by
  simp [Holds,top,Function.comp_def,all,neighbor_sum all nd,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,le_sub_iff_add_le,sub_le_iff_le_add,add_comm]

#print axioms check_iff
#print axioms geometry_iff
#print axioms advance_iff
#print axioms top_iff
end CorrelationClustering.Astra.LP
