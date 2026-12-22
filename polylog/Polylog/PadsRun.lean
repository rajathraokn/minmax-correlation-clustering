import Polylog.WindowRun

/-! Generate each closed strip once. Keep the light strips in numerical order, including empty strips and repeated sets. Each surviving row is its own payload. -/

namespace Polylog.Exact.PadBits
open Compile Work Fund Anchor Padded
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open ScaleInput (node)
open SparseBits (after)
attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

section
variable {V I : Type}

def strip (X : Finset V) (x : V → ℚ) (z : ℚ) (k : ℕ) :=
  X.filter (fun v => InI (1/8) z k (x v))

def lightRows (X : Finset V) (x : V → ℚ) (z : ℚ) (P H s : ℕ) :=
  ((List.range P).map (strip X x z)).filter (fun t => decide (4*H*t.card ≤ s))

variable (B : Bank V I) (i : I)

theorem light_indices :
    (List.range B.P).filter (fun k =>
      decide (4*B.H*(strip B.pts (B.y₀ i) B.width k).card ≤ B.s)) = (B.available i).sort := by
  rw [← Finset.sort_range,ProbeBits.sort_filter]
  congr 1
  ext k
  rw [Finset.mem_filter]
  simp only [Bank.available,heavy,strip,Finset.mem_sdiff,Finset.mem_filter,not_and,not_lt]
  tauto

theorem light_order :
    lightRows B.pts (B.y₀ i) B.width B.P B.H B.s =
      (B.available i).sort.map (strip B.pts (B.y₀ i) B.width) := by
  rw [lightRows,List.filter_map,← light_indices]
  rfl

theorem light_size :
    (lightRows B.pts (B.y₀ i) B.width B.P B.H B.s).length = (B.available i).card := by
  rw [light_order, List.length_map, Finset.length_sort]
end

/-! The ticket uses the rank among light strips. The lower bound on the number of such strips ensures that lookup succeeds even if a payload is empty. -/

section
variable {V I : Type} [LinearOrder V]

def rowsWord (rows : List (Finset V)) (c : V → Word) := listKey (setKey c) rows

theorem read_row (B : Bank V I) (i : I) (c : V → Word) {j : ℕ} (hj : j < B.count) :
    WordList.Lookup.run (pairBits (j.bits,
      rowsWord (lightRows B.pts (B.y₀ i) B.width B.P B.H B.s) c)) =
        setKey c (B.pad (i,j)) := by
  have ha := hj.trans_le (B.enough i)
  have hs : j < (B.available i).sort.length := by simpa only [Finset.length_sort] using ha
  rw [rowsWord,light_order,listKey,WordList.Lookup.run_encode,List.getElem?_map,
    List.getElem?_map,List.getElem?_eq_getElem hs]
  simp only [Option.map_some,Option.getD_some,Bank.pad,Bank.slot,dite_eq_left ha]
  rfl

theorem read_at {α : Type} (l : List α) (c : α → Word) (i : Fin l.length) :
    WordList.Lookup.run (pairBits (i.val.bits,listKey c l)) = c (l.get i) := by
  rw [listKey,WordList.Lookup.run_encode,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl
end

/-! For a regular center, the strip payload uses the frozen local domain and the joint baseline metric at the selected pair. -/

section
variable {V : Type} [LinearOrder V] [Fintype V]

def forPair (T : Table V) (F : Scene V) (p : V × V) :=
  rowsWord (lightRows (F.localSet p.1) (fun u => Shared.avg (F.A p.1) (T.metric 0 p u))
    T.width T.slots T.H T.s) node

theorem table_row (T : Table V) (F : Scene V) (c : V) (regular : (F.localSet c).card ≤ T.s)
    (i : Table.Index F c) {j : ℕ} (hj : j < (T.bank F c).count) :
    WordList.Lookup.run (pairBits (j.bits,forPair T F (Table.pair F c i))) =
      setKey node ((T.bank F c).pad (i,j)) := by
  have hx : (T.bank F c).pts = F.localSet c := ite_eq_left regular
  have e := read_row (T.bank F c) i node hj
  rw [hx] at e
  exact e
end

/-! Two ordinary list lookups recover the tag from a center and its local opponent and strip ranks. Correctness here assumes the ordered opponent and light-row lists. -/

section
open Fund.Sheet

def assemble (center opponentsWord light q w : Word) :=
  let v := WordList.Lookup.run (pairBits (q,opponentsWord))
  let domain := WordList.Lookup.run (pairBits (w,light))
  pairBits (domain,pairBits (center,v))

noncomputable def assemble_machine {c o l i j : Word → Word}
    (center : PolyComputes c) (opp : PolyComputes o) (light : PolyComputes l)
    (q : PolyComputes i) (w : PolyComputes j) :
    PolyComputes (fun x => assemble (c x) (o x) (l x) (i x) (j x)) :=
  let v := after (q.pair opp) WordList.Lookup.run_computes
  let domain := after (w.pair light) WordList.Lookup.run_computes
  domain.pair (center.pair v)

variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} {h : D.Ready A r P} {j : ℕ} (a : D.active A r j)
    (w : Window h j)

theorem assemble_eq :
    let F := (D.schedule A r).scene r j
    let T := (interval h a).table
    assemble (node w.center) (listKey node (opponents F w.center))
      (forPair T F (w.pair a).val) w.opponent.val.bits w.index.bits =
        WindowBits.windowTag a w := by
  let F := (D.schedule A r).scene r j
  let T := (interval h a).table
  have reg : (F.localSet w.center).card ≤ T.s := w.size
  have hj : w.index < (T.bank F w.center).count := w.slot
  have value : (w.pair a).val = Table.pair F w.center w.opponent := rfl
  dsimp only [assemble]
  rw [value,read_at,table_row T F w.center reg w.opponent hj]
  rfl
end

end Polylog.Exact.PadBits
