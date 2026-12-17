import CorrelationClustering.AstraGridTrace

namespace CorrelationClustering.Astra.Exec.Bits.Radial

variable {V : Type*} [DecidableEq V]

def meterAny (xs : List V) (S : Finset V) (f : V → Bool × ℕ) :=
  let s := meterSelect xs S f
  (decide s.1.Nonempty,s.2)

theorem meterAny_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (S : Finset V)
    (f : V → Bool × ℕ) (p : V → Prop) [DecidablePred p] (C : ℕ)
    (h : ∀ x, ((f x).1 = true ↔ p x) ∧ (f x).2 ≤ C) :
    ((meterAny xs S f).1 = true ↔ ∃ x ∈ S, p x) ∧ (meterAny xs S f).2 ≤ S.card*C := by
  obtain ⟨eq,u⟩ := meterSelect_spec all nd S f p C h
  exact ⟨by simp only [meterAny,eq,decide_eq_true_eq,Finset.filter_nonempty_iff],u⟩

def meterJoin (xs : List V) (d : V → V → ℚ) (S U : Finset V) (u : ℕ)
    (p : V → Option V) (f : V → V) :=
  let hit := meterSelect xs U (fun a => meterAny xs S (fun b =>
    if b ∈ U then (false,0) else
    let z := test (d b a) 1 (4*u)
    (z.1.2,z.2)))
  let out := labelTable xs (attach U p f (· ∈ hit.1.image f))
  ((out.1,out.2 + U.card*S.card),hit.2)

theorem meterJoin_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (S U : Finset V) (m k Z u : ℕ)
    (p : V → Option V) (f : V → V) (hu : 4*u ≤ 32768*Z) :
    let a := meterJoin xs d S U u p f
    a.1 = join xs d S U u p f ∧ a.2 ≤ a.1.2 * (room xs d m k Z)^4 := by
  let row := fun a => meterAny xs S (fun b =>
    if b ∈ U then (false,0) else
    let z := test (d b a) 1 (4*u)
    (z.1.2,z.2))
  obtain ⟨eq,v⟩ := meterSelect_spec all nd U row
    (fun a => ∃ b ∈ S, b ∉ U ∧ (test (d b a) 1 (4*u)).1.2)
    (S.card*(room xs d m k Z)^4) (by
      intro a
      apply meterAny_spec all nd
      intro b
      by_cases hb : b ∈ U
      · simp [hb]
      · simp only [hb,if_false,not_false_eq_true,true_and]
        exact room_test all d m k Z b a (by omega) (Or.inl hu))
  constructor
  · exact congrArg (fun A : Finset V =>
      let out := labelTable xs (attach U p f (· ∈ A.image f))
      (out.1,out.2+U.card*S.card)) eq
  · apply v.trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

def meterPack (xs : List V) (d : V → V → ℚ) (u : ℕ) : List V → (Finset V × ℕ) × ℕ
  | [] => ((∅,0),0)
  | x::rest =>
    let tail := meterPack xs d u rest
    let Q := tail.1.1
    let a := meterAny xs Q (fun y =>
      let z := test (d x y) 2 (256*u)
      (z.1.1,z.2))
    ((if a.1 then Q else insert x Q,tail.1.2+2*Q.card),tail.2+a.2)

theorem meterPack_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (m k Z u : ℕ) (hu : 256*u ≤ 32768*Z) (ls : List V) :
    let a := meterPack xs d u ls
    a.1 = packCount (near d u) ls ∧ a.2 ≤ a.1.2 * (room xs d m k Z)^4 := by
  induction ls with
  | nil => simp [meterPack,packCount]
  | cons x ls ih =>
    let Q := (meterPack xs d u ls).1.1
    obtain ⟨e,b⟩ := meterAny_spec all nd Q
      (fun y => ((test (d x y) 2 (256*u)).1.1,(test (d x y) 2 (256*u)).2))
      (fun y => near d u x y = true) ((room xs d m k Z)^4)
      (fun y => ⟨Iff.rfl,room_test all d m k Z x y (by omega) (Or.inl hu)⟩)
    constructor
    · unfold Q at e
      simp only [meterPack,e]
      simp only [ih.1,packCount]
    · dsimp only [meterPack]
      rw [Nat.add_mul]
      exact Nat.add_le_add ih.2 (b.trans (Nat.mul_le_mul_right _ (by unfold Q; omega)))

#print axioms meterAny_spec
#print axioms meterJoin_spec
#print axioms meterPack_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
