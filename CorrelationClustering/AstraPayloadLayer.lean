import CorrelationClustering.AstraPayloadGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceAny {V : Type*} [DecidableEq V] (xs : List V) (U : Finset V)
    {p q : V → Bool × ℕ} (h : ∀ i, WithinTwice (p i) (q i)) :
    WithinTwice (meterAny xs U p) (meterAny xs U q) := by
  have s := twiceSelect xs U h
  exact ⟨by simp only [meterAny,s.1],s.2⟩

#print axioms twiceAny
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twicePack (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (u : ℕ) (ps : List (Fin n)) :
    WithinTwice (indexedPack xs (withBits get) u ps) (indexedPack xs get u ps) := by
  induction ps with
  | nil => simp [WithinTwice,indexedPack]
  | cons x ps ih =>
    have h := twiceAny xs (indexedPack xs get u ps).1.1 (fun y => twiceProbe get 2 (256*u) y x)
    simp only [WithinTwice,indexedPack,ih.1,h.1,mul_add]
    exact ⟨trivial,Nat.add_le_add ih.2 h.2⟩

#print axioms twicePack
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceBranch (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S Q : Finset (Fin n)) (next : Resume (Fin n)) :
    WithinTwice (indexedBranch xs (withBits get) S Q next) (indexedBranch xs get S Q next) := by
  have edge (a b : Fin n × Fin n) :
      WithinTwice (edgeProbe (withBits get) a b) (edgeProbe get a b) := by
    have h := (payloadProbes get 0 0 a.1 b.2 a b).2
    simp only [edgeProbe,WithinTwice,withBits,readBits] at *
    exact ⟨trivial,by omega⟩
  unfold indexedBranch
  split
  · let ps := (enumerate xs Q).product (enumerate xs Q)
    have h := twiceSort edge ps.length ps
    dsimp only [ps] at h
    exact ⟨by simp only [h.1],h.2⟩
  · exact ⟨rfl,le_refl _⟩

#print axioms twiceBranch
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceJoin (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S U : Finset (Fin n)) (u : ℕ) (p : Fin n → Option (Fin n)) (f : Fin n → Fin n) :
    WithinTwice (indexedJoin xs (withBits get) S U u p f) (indexedJoin xs get S U u p f) := by
  let row := fun (g : Fin n → Fin n → ℚ × ℕ) a => meterAny xs S (fun b =>
    if b ∈ U then (false,0) else
    let r := g b a
    let z := test r.1 1 (4*u)
    (z.1.2,z.2+r.2))
  have rows (a) : WithinTwice (row (withBits get) a) (row get a) := by
    apply twiceAny
    intro b
    split
    · exact ⟨rfl,le_refl _⟩
    · have h := testPayload (get b a).1 1 (4*u)
      simp only [WithinTwice,withBits,readBits]
      exact ⟨trivial,by omega⟩
  have t := twiceSelect xs U rows
  dsimp only [row] at t
  exact ⟨congrArg (fun A : Finset (Fin n) =>
    let out := labelTable xs (attach U p f (· ∈ A.image f))
    (out.1,out.2+U.card*S.card)) t.1,t.2⟩

#print axioms twiceJoin
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem twiceLayer (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (child : Finset (Fin n) → Result (Fin n))
    (next : Resume (Fin n)) (fee : ℕ → ℕ → ℕ) :
    let a := indexedLayer xs (withBits get) S m u L k M child next fee
    let b := indexedLayer xs get S m u L k M child next fee
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 ≤ 2*b.2.2 := by
  have g := twiceGrid xs get S m u L k M
  have p := twicePack xs get u
  have b := twiceBranch xs get
  have j := twiceJoin xs get S
  simp only [indexedLayer,g.1,fun t => (p t).1,fun s q r => (b s q r).1,
    fun U a v f => (j U a v f).1,mul_add]
  exact ⟨trivial,trivial,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add g.2
    (p _).2) (b _ _ _).2) (j _ _ _ _).2⟩

#print axioms twiceLayer
end CorrelationClustering.Astra.Exec.Bits.Radial
