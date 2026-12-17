import CorrelationClustering.AstraScoreTrace

namespace CorrelationClustering.Astra.Exec.Bits.Radial

def meterMemo {V A : Type*} [DecidableEq V] (xs : List V) (f : V → A × ℕ) (fallback : V → A) :=
  let rows := xs.map (fun x => (x,f x))
  ((fun x => fetch (fallback x) x (rows.map (fun r => (r.1,r.2.1)))),
    (rows.map (fun r => r.2.2)).sum)

theorem meterMemo_spec {V A : Type*} [DecidableEq V] (xs : List V)
    (f : V → A × ℕ) (g fallback : V → A) (C : ℕ) (h : ∀ i, (f i).1 = g i ∧ (f i).2 ≤ C) :
    (meterMemo xs f fallback).1 = memo xs g fallback ∧
    (meterMemo xs f fallback).2 ≤ xs.length*C := by
  constructor
  · have eq (i : V) := (h i).1
    simp only [meterMemo,memo,List.map_map,Function.comp_def,eq]
  · simp only [meterMemo,List.map_map,Function.comp_def]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * C)]
      exact Nat.add_le_add (h x).2 ih

def meterFirst {V : Type*} (p : V → Bool × ℕ) : List V → Option V × ℕ
  | [] => (none,0)
  | y::ys =>
    let z := p y
    if z.1 then (some y,z.2) else
    let a := meterFirst p ys
    (a.1,z.2+a.2)

theorem meterFirst_spec {V : Type*} (p : V → Bool × ℕ) (C : ℕ) (h : ∀ i, (p i).2 ≤ C)
    (cs : List V) :
    (meterFirst p cs).1 = firstCenter (fun y => (p y).1) cs ∧
    (meterFirst p cs).2 ≤ cs.length*C := by
  induction cs with
  | nil => simp [meterFirst,firstCenter]
  | cons y ys ih =>
    simp only [meterFirst,firstCenter,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * C)]
    split
    · exact ⟨rfl,(h y).trans (Nat.le_add_right _ _)⟩
    · exact ⟨ih.1,Nat.add_le_add (h y) ih.2⟩

variable {V : Type*} [DecidableEq V]

def meterBall (xs : List V) (d : V → V → ℚ) (U : Finset V) (j : ℤ) (L : ℕ) (x : V) :=
  let rows := (enumerate xs U).map (fun y => (y,test (d y x) j L))
  (((rows.filter (fun r => r.2.1.1)).map Prod.fst).toFinset,
    (rows.map (fun r => r.2.2)).sum)

theorem meterBall_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (m k Z : ℕ) (U : Finset V) (j : ℤ) (L : ℕ)
    (hj : j.natAbs ≤ 4*m+1 ∨ j.natAbs ≤ 8*k+1 ∨ j.natAbs ≤ 2)
    (hl : L ≤ 32768*Z ∨ L = lightZ k Z) (x : V) :
    (meterBall xs d U j L x).1 = ball d U j L x ∧
    (meterBall xs d U j L x).2 ≤ U.card*(room xs d m k Z)^4 := by
  constructor
  · ext y
    simp [meterBall,ball,enumerate,all,List.mem_map]
    generalize test (d y x) j L = z
    rcases z with ⟨⟨a,b⟩,c⟩
    cases a <;> cases b <;> simp
  · have clean : (enumerate xs U).Nodup := nd.filter _
    simp only [meterBall,List.map_map,Function.comp_def,← List.sum_toFinset _ clean,enum_eq all]
    exact ball_bill all d m k Z x U j L hj hl

#print axioms meterMemo_spec
#print axioms meterFirst_spec
#print axioms meterBall_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
