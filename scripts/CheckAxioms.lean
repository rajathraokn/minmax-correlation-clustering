import MinMaxCorrelationClustering
import MinMaxCorrelationClustering.Eventual

/-! Run with `lake env lean scripts/CheckAxioms.lean` after `lake build`.
Each `#print axioms` line should list exactly `propext`, `Classical.choice` and `Quot.sound`. -/

#check @CorrelationClustering.Astra.Exec.Bits.Radial.Device.astra_minmax
#check @CorrelationClustering.Astra.Exec.Bits.Radial.Device.astra_eventual
#check @CorrelationClustering.Astra.Exec.Bits.Radial.Device.astra_runtime
#check @CorrelationClustering.Astra.Exec.Bits.Radial.Device.outputBits_injective
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.astra_minmax
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.astra_eventual
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.astra_runtime
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.outputBits_injective
