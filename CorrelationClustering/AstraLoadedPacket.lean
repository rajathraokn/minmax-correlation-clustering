import CorrelationClustering.AstraPackedIndex

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {xs : List V} {r : ℕ}

def recoveredKeys (xs : List V) (r : ℕ) (cs : List (Col V)) (hc : cs = columns xs r) :
    List (Vars xs r) :=
  cs.attach.map fun j => ⟨j.1,List.mem_toFinset.mpr (hc ▸ j.2)⟩

theorem recoveredKeys_eq (cs : List (Col V)) (hc : cs = columns xs r) :
    recoveredKeys xs r cs hc = keys xs r := by subst cs; rfl

/-- Feed the recovered keys to the dense stream, solver and clipping pass.
Only the type of the packet refers to the specification list. -/
def loadedPacket (xs : List V) (r : ℕ) (rs : List (Row V)) (ks : List (Vars xs r))
    (hk : ks = keys xs r) : Packet xs r × ℕ × ℕ :=
  let h := (heightCode xs.length).run
  let ids := indices rs
  let block := Bits.storeRows (Bits.rowKey xs.length) (Bits.keyTest xs r) ids ks
    (fun i j => Bits.entryWord h.1 j.1 i.1.terms)
  let t := block.1
  let z := Bits.solveReads (Bits.rowKey xs.length) (Bits.keyTest xs r)
    (Bits.rowFeeKey xs.length r) (5*r+6) ids ks t.1 (right rs) h.1
  let lane := (Bits.laneCode xs.length r).run
  let size := (Bits.packetCode xs.length r).run
  let clip := Bits.clipAt size.1 (Bits.packetCode_eq xs.length r)
  let p : Packet xs r := (clip (max 1 z.1.1),
    ⟨ks.map (fun j => clip (z.1.2 j)),by rw [List.length_map,hk]; simp [keys]⟩)
  let aux := size.2 + lane.2 + Bits.packFee ks.length (5*r+6) size.1
  (p,lane.1,(z.2+h.2+t.2+block.2+aux)*(1+Bits.probeFee ks.length (5*r+6)))

theorem loadedPacket_eq (rs : List (Row V)) (ks : List (Vars xs r)) (hk : ks = keys xs r) :
    loadedPacket xs r rs ks hk = packedIndex xs r rs := by subst ks; rfl

omit [DecidableEq V] in
def loadedTable (cs : List (Col V)) (p : Packet xs r) : Prepared V × ℕ :=
  (⟨max 1 p.1.val,cs.zip (p.2.val.map Fin.val)⟩,2*cs.length+1)

omit [DecidableEq V] in
theorem loadedTable_spec (p : Packet xs r) :
    (loadedTable (columns xs r) p).1 = (prepare p).1 ∧
    (loadedTable (columns xs r) p).2 ≤ (prepare p).2 := by
  simp only [loadedTable,prepare,(wordMeter_spec xs r).1,columns]
  exact ⟨trivial,by omega⟩

#print axioms loadedPacket_eq
#print axioms loadedTable_spec
end CorrelationClustering.Astra.Exec
