import CorrelationClustering.AstraSeedSolver

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {xs : List V} {r : ℕ}

def seedPacket (xs : List V) (r : ℕ) (rs : List (Row V)) (ks : List (Vars xs r))
    (hk : ks = keys xs r) : Packet xs r × ℕ × ℕ :=
  let h := (heightCode xs.length).run
  let ids := indices rs
  let block := Bits.storeRows (Bits.rowKey xs.length) (Bits.keyTest xs r) ids ks
    (fun i j => Bits.entryWord h.1 j.1 i.1.terms)
  let t := block.1
  let z := Bits.seedSolve (Bits.rowKey xs.length) (Bits.keyTest xs r)
    (Bits.rowFeeKey xs.length r) (5*r+6) ids ks t.1 (right rs) h.1
  let lane := (Bits.laneCode xs.length r).run
  let size := (Bits.packetCode xs.length r).run
  let clip := Bits.clipAt size.1 (Bits.packetCode_eq xs.length r)
  let p : Packet xs r := (clip (max 1 z.1.1),
    ⟨ks.map (fun j => clip (z.1.2 j)),by rw [List.length_map,hk]; simp [keys]⟩)
  let aux := size.2 + lane.2 + Bits.packFee ks.length (5*r+6) size.1
  (p,lane.1,(z.2+h.2+t.2+block.2+aux)*(1+Bits.probeFee ks.length (5*r+6)))

theorem seedPacket_eq (all : ∀ i, i ∈ xs) (rs : List (Row V)) (ks : List (Vars xs r))
    (hk : ks = keys xs r) :
    seedPacket xs r rs ks hk = loadedPacket xs r rs ks hk := by
  subst ks
  simp only [seedPacket,loadedPacket, Bits.seedSolve_eq _ _ _ _ _ _ _ _ _
    (Bits.keyTest_spec all r) (keys_all xs r)]

#print axioms seedPacket_eq
end CorrelationClustering.Astra.Exec
