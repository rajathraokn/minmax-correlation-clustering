import CorrelationClustering.AstraJoinTrace
import CorrelationClustering.AstraTreeTrace

namespace CorrelationClustering.Astra.Exec.Bits.Radial

variable {V : Type*} [DecidableEq V]

abbrev Resume (V : Type*) := Finset V → List V → Finset (Sym2 V) → Result V

def treeChild (xs : List V) (d : V → V → ℚ) (next : Resume V) : Heavy V := fun S qs =>
  let t := binaryTree xs d qs
  (next S qs t.1,t.2)

def meterBranch (xs : List V) (d : V → V → ℚ) (S Q : Finset V) (next : Resume V) :=
  if 1 < Q.card then
    let qs := enumerate xs Q
    let t := meterTree xs d qs
    ((next S qs t.1.1,t.1.2),t.2)
  else (((rep xs (fun _ => ()),0),0),0)

theorem meterBranch_spec {xs : List V} (all : ∀ i, i ∈ xs)
    (d : V → V → ℚ) (m k Z : ℕ) (S Q : Finset V) (next : Resume V) :
    let a := meterBranch xs d S Q next
    a.1 = branch xs S Q (treeChild xs d next) ∧ a.2 ≤ a.1.2*(room xs d m k Z)^4 := by
  dsimp only [meterBranch,branch,treeChild]
  split
  · obtain ⟨eq,u⟩ := meterTree_spec all d m k Z (enumerate xs Q)
    exact ⟨by simp only [eq],u⟩
  · exact ⟨rfl,Nat.zero_le _⟩

theorem layer_bill {g p b j n C G P B J : ℕ} (a : ℕ) (s : ℕ)
    (hg : G ≤ (g+n*n)*C) (hp : P ≤ p*C) (hb : B ≤ b*C) (hj : J ≤ j*C) :
    G+P+B+J ≤ (g+(a+p+b+s+j)+n*n)*C := by
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hg hp) hb) hj).trans
  rw [← Nat.add_mul,← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def meterLayer (xs : List V) (d : V → V → ℚ) (S : Finset V) (m u L k M : ℕ)
    (child : Finset V → Result V) (next : Resume V) (fee : ℕ → ℕ → ℕ) :=
  let grid := meterGrid xs d S m u L k M
  let prepared := grid.1.1
  let out := prepared.1.1
  let U := out.2
  let ps := prepared.1.2
  let tab := runJobs xs U ps child
  let H := U.filter (fun v => tab.1 v = blank ps)
  let pack := meterPack xs d u (enumerate xs H)
  let b := meterBranch xs d H pack.1.1 next
  let f := labelTable xs (splitKey tab.1 (blank ps) b.1.1.1)
  let joined := meterJoin xs d S U u out.1 f.1
  let g := prepared.2 + (tab.2.2 + pack.1.2 + b.1.2 + f.2 + joined.1.2)
  ((joined.1.1,fee g grid.1.2 + tab.2.1 + b.1.1.2),g,grid.2+pack.2+b.2+joined.2)

theorem meterLayer_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (S : Finset V) (m k Z M : ℕ)
    (child : Finset V → Result V) (next : Resume V) (fee : ℕ → ℕ → ℕ) :
    let a := meterLayer xs d S m (128*Z) (lightZ k Z) k M child next fee
    a.1 = radialLayer xs d S m (128*Z) (lightZ k Z) k M child (treeChild xs d next) fee ∧
    a.2.2 ≤ (a.2.1 + xs.length*xs.length) * (room xs d m k Z)^4 := by
  let grid := meterGrid xs d S m (128*Z) (lightZ k Z) k M
  let out := grid.1.1.1.1
  let ps := grid.1.1.1.2
  let tab := runJobs xs out.2 ps child
  let H := out.2.filter (fun v => tab.1 v = blank ps)
  let pack := meterPack xs d (128*Z) (enumerate xs H)
  let b := meterBranch xs d H pack.1.1 next
  let f := labelTable xs (splitKey tab.1 (blank ps) b.1.1.1)
  obtain ⟨eg,g⟩ := meterGrid_spec all nd d S m k Z M
  obtain ⟨ep,p⟩ := meterPack_spec all nd d m k Z (128*Z) (by omega) (enumerate xs H)
  obtain ⟨eb,v⟩ := meterBranch_spec all d m k Z H pack.1.1 next
  obtain ⟨ej,j⟩ := meterJoin_spec all nd d S out.2 m k Z (128*Z) out.1 f.1 (by omega)
  constructor
  · dsimp only [f,b,pack,H,tab,out,ps,grid] at ej eb ep
    simp only [meterLayer,ej]
    simp only [eb]
    simp only [ep]
    simp only [eg,radialLayer]
  · exact layer_bill tab.2.2 f.2 g p v j

#print axioms meterBranch_spec
#print axioms layer_bill
#print axioms meterLayer_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
