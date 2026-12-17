import CorrelationClustering.AstraPayloadOps

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceProbe (get : Fin n → Fin n → ℚ × ℕ) (j : ℤ) (L : ℕ) (x y : Fin n) :
    WithinTwice (probeAt (withBits get) j L x y) (probeAt get j L x y) := by
  have h := testPayload (get y x).1 j L
  simp only [WithinTwice,probeAt,withBits,readBits]
  exact ⟨trivial,by omega⟩

#print axioms twiceProbe
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceCount (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (U : Finset (Fin n)) (j : ℤ) (L : ℕ) (x : Fin n) :
    WithinTwice (indexedCount xs (withBits get) U j L x) (indexedCount xs get U j L x) := by
  unfold indexedCount
  induction enumerate xs U with
  | nil => simp [WithinTwice]
  | cons y ys ih =>
    have h := (twiceProbe get j L x y).2
    simp only [WithinTwice,List.map_cons,List.sum_cons,Prod.fst_add,Prod.snd_add,ih.1]
    rw [mul_add]
    exact ⟨rfl,Nat.add_le_add h ih.2⟩

#print axioms twiceCount
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceScore (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (U T : Finset (Fin n)) (L p q j : ℕ) :
    WithinTwice (indexedScore xs (withBits get) U T L p q j) (indexedScore xs get U T L p q j) := by
  have h := twiceCount xs get U
  simp only [WithinTwice,indexedScore,List.map_map,Function.comp_def,fun i l x => (h i l x).1]
  refine ⟨trivial,twiceSum _ _ _ (fun x => ?_)⟩
  rw [mul_add]
  exact Nat.add_le_add (h _ _ _).2 (h _ _ _).2

#print axioms twiceScore
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceWindow (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (U : Finset (Fin n)) (j L : ℕ) :
    WithinTwice (indexedWindow xs (withBits get) U j L) (indexedWindow xs get U j L) := by
  have ball (i : ℤ) (x : Fin n) :
      WithinTwice (indexedBall xs (withBits get) U i L x) (indexedBall xs get U i L x) :=
    twiceSelect xs U (twiceProbe get i L x)
  let z := (neighbors j).1
  have a := twiceMemo xs (fun _ => ∅) (ball z.2)
  unfold indexedWindow
  dsimp only
  dsimp only [z] at a
  rw [a.1]
  let outer := meterMemo xs (indexedBall xs get U (neighbors j).1.2 L) (fun _ => ∅)
  let sub := fun g x =>
    let t := indexedBall xs g U (neighbors j).1.1 L x
    (outer.1 x \ t.1,t.2)
  have t := twiceMemo xs (fun _ => ∅) (p := sub (withBits get)) (q := sub get)
    (fun x => ⟨by simp only [sub,(ball _ x).1],(ball _ x).2⟩)
  exact ⟨congrArg (fun s => (s,outer.1)) t.1,
    by dsimp only; rw [mul_add]; exact Nat.add_le_add a.2 t.2⟩

#print axioms twiceWindow
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twicePartition (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (pts : List (Fin n)) (T : Finset (Fin n)) (r L p q : ℕ) :
    WithinTwice (indexedPartition xs (withBits get) pts T r L p q)
      (indexedPartition xs get pts T r L p q) := by
  have a := twiceScan (twiceScore xs get pts.toFinset T L p q) (ticks r)
  have w := twiceWindow xs get pts.toFinset
  have b (cs : List (Fin n)) (j : ℕ) :
      WithinTwice (indexedLabels xs (withBits get) cs j L) (indexedLabels xs get cs j L) :=
    twiceMemo xs (fun _ => none) (fun x => twiceFirst (twiceProbe get j L x) cs)
  simp only [WithinTwice,indexedPartition,a.1,fun j => (w j L).1,
    fun cs j => (b cs j).1,mul_add]
  exact ⟨trivial,Nat.add_le_add (Nat.add_le_add a.2 (w _ _).2) (b _ _).2⟩

#print axioms twicePartition
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceCover (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (U : Finset (Fin n)) (L k j : ℕ) (T : Finset (Fin n)) :
    WithinTwice (indexedCover xs (withBits get) U L k j T) (indexedCover xs get U L k j T) := by
  induction j generalizing T with
  | zero => simp [WithinTwice,indexedCover]
  | succ j ih =>
    have p := twicePartition xs get (enumerate xs U) T (2*k) L 1 2
    simp only [WithinTwice,indexedCover,p.1,fun t => (ih t).1,mul_add]
    exact ⟨trivial,Nat.add_le_add p.2 (ih _).2⟩

#print axioms twiceCover
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceGrid (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) :
    WithinTwice (indexedGrid xs (withBits get) S m u L k M) (indexedGrid xs get S m u L k M) := by
  have p := twicePartition xs get (enumerate xs S) (enumerate xs S).toFinset m u k m
  have t (U : Finset (Fin n)) :
      WithinTwice (indexedLight xs (withBits get) U (256*u) M) (indexedLight xs get U (256*u) M) := by
    apply twiceSelect
    intro x
    have row := twiceSelect xs U (fun y => twiceProbe get 1 (256*u) y x)
    exact ⟨by simp only [row.1],row.2⟩
  have c := twiceCover xs get
  simp only [WithinTwice,indexedGrid,p.1,fun U => (t U).1,fun U a b j T => (c U a b j T).1,mul_add]
  exact ⟨trivial,Nat.add_le_add (Nat.add_le_add p.2 (t _).2) (c _ _ _ _ _).2⟩

#print axioms twiceGrid
end CorrelationClustering.Astra.Exec.Bits.Radial
