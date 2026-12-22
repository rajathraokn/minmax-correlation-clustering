import Polylog.EventSize

/-! The generated-history invariant bounds every stored tree, even if a later record hides it. Add the owner key before charging the length of the list. -/
namespace Polylog.Exact.EventBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open FlatNet (chunk fresh resize)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

open ScaleInput (bagBound)
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {S : Shelf V} {L : EventLog V}

theorem keys_size (ok : (chooseScale G.verts.card b).Valid)
    (gen : Lookup.Generated G b k (Lookup.pick G b k) S L) :
    ∀ e ∈ L, (owner e.1).length ≤ ownerLimit (chooseScale G.verts.card b) := by
  induction gen with
  | start => simp
  | @next S L x a r u j prev req hit v loc fail step ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact owner_size ok u.ready.path
    · exact ih e old

def payloadLimit (A : Scale) (n m : ℕ) :=
  2*ownerLimit A + 1 + FlatNet.storage (n + m*n^2)

def journalLimit (A : Scale) (n m : ℕ) := bagBound m (payloadLimit A n m)

theorem journal_size (valid : Compute.Good G b k L) :
    (journal node L).length ≤
      journalLimit (chooseScale G.verts.card b) (Fintype.card V) L.length := by
  obtain ⟨_,S,mem⟩ := valid.memory
  have gen : Lookup.Generated G b k (Lookup.pick G b k) S L := mem.2.2
  have bound := keys_size (choose_valid valid.size valid.positive) gen
  let n := Fintype.card V
  have e := UnitBox.fields_length
    (L := payloadLimit (chooseScale G.verts.card b) n L.length) (L.map (record node)) (by
      intro w hw
      obtain ⟨item,m,rfl⟩ := List.mem_map.mp hw
      have ht := gen.stored_size item m
      have chunkBound := FlatNet.chunk_size (n := n+L.length*n^2) (V := V)
        (Nat.le_add_right ..) ∅ item.2 (ht.trans (Nat.le_add_left ..))
      rw [← suffix_eq,List.length_append] at chunkBound
      have keys := bound item m
      simp only [record,pairBits_length,payloadLimit]
      omega)
  rw [Fund.Packed.fields_eq,List.length_map] at e
  exact e

end Polylog.Exact.EventBits
