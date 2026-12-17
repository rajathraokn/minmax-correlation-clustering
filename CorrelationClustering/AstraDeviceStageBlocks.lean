import CorrelationClustering.AstraDevicePrefaceRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def relayTransfer := mirrorTable (exchangeTable relay)

theorem relay_transfer (x a t z v : Tape) :
    Stops relayTransfer (.wfst,protect x.reverse a,t,z,v)
      (.halt,a,protect x t,z,v) (2*x.length+1) := by
  have h := relay_emit v x.reverse a z t
  rw [List.reverse_reverse,List.length_reverse] at h
  exact mirror_stops (exchange_run (show Stops relay (.wfst,v,protect x.reverse a,z,t)
    (.halt,v,a,z,protect x t) (2*x.length+1) from ⟨h,rfl⟩))

#print axioms relay_transfer
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def stageBlocks := seqTable relayTransfer preface (fun _ => PrefacePC.s0)
def stageCost (x B : Tape) := 2*B.length+1+1+(4*x.length+3*B.length+6)

theorem stage_blocks (B t x v : Tape) :
    Stops stageBlocks (.inl .wfst,protect B.reverse [],t,x,v)
      (.inr .halt,protect B.reverse (protect (false::x).reverse []),t,x,v) (stageCost x B) := by
  exact seq_stops (fun _ => PrefacePC.s0)
    (relay_transfer B [] t x v) (preface_run x B t v)

#print axioms stage_blocks
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
