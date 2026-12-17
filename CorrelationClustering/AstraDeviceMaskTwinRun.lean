import CorrelationClustering.AstraDeviceMaskTwinRestore

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_twin_run (U w s a z v : Tape) :
    Stops maskTwin (MaskTwinPC.start, a, protect U.reverse (protect w s), z, v)
      (MaskTwinPC.halt, a,
        false :: protect U.reverse (false :: false :: protect (false :: protect U w) s), z, v)
      (14 * U.length + 12) := by
  have h1 : drive maskTwin 1
      (MaskTwinPC.start, a, twinTag U.reverse (false :: protect w s), z, v) =
      some (MaskTwinPC.cp1, twinTag [] (false :: a), twinTag U.reverse (false :: protect w s), z,
        twinTag [] (false :: v)) := rfl
  have h2 := mask_twin_copy U.reverse [] (protect w s) (false :: a) z (false :: v)
  have h3 : drive maskTwin 1
      (MaskTwinPC.rv0, twinTag U (false :: a), protect w s, z, twinTag U (false :: v)) =
      some (MaskTwinPC.rv1, twinTag U (false :: a), protect w s, twinTag [] (false :: z),
        twinTag U (false :: v)) := rfl
  have h4 := mask_twin_rev U [] a (protect w s) (false :: z) (twinTag U (false :: v))
  have h5 : drive maskTwin 2
      (MaskTwinPC.ex0, a, protect w s, twinTag U.reverse (false :: z), twinTag U (false :: v)) =
      some (MaskTwinPC.ex2, a, twinQuad [] (true :: false :: protect w s),
        twinTag U.reverse (false :: z), twinTag U (false :: v)) := rfl
  have h6 := mask_twin_expand U.reverse [] z a (true :: false :: protect w s)
    (twinTag U (false :: v))
  have h7 : drive maskTwin 4
      (MaskTwinPC.fn1, a, false :: twinQuad U (true :: false :: protect w s), z,
        twinTag U (false :: v)) =
      some (MaskTwinPC.rs1, a,
        twinTag [] (false :: false :: false :: true :: false ::
          twinQuad U (true :: false :: protect w s)), z, twinTag U (false :: v)) := rfl
  have h8 := mask_twin_restore U [] v a
    (false :: false :: false :: true :: false :: twinQuad U (true :: false :: protect w s)) z
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h2 h4 h6 h8
  have key := mask_twin_chain (mask_twin_chain (mask_twin_chain (mask_twin_chain (mask_twin_chain (mask_twin_chain
    (mask_twin_chain h1 h2) h3) h4) h5) h6) h7) h8
  have hmain : drive maskTwin (14 * U.length + 12)
      (MaskTwinPC.start, a, protect U.reverse (protect w s), z, v) =
      some (MaskTwinPC.halt, a,
        false :: protect U.reverse (false :: false :: protect (false :: protect U w) s),
        z, v) := by
    rw [mask_twin_protect U.reverse (protect w s),
      mask_twin_protect U.reverse (false :: false :: protect (false :: protect U w) s),
      mask_twin_final U w s]
    exact mask_twin_cast key (by omega)
  exact And.intro hmain rfl

#print axioms mask_twin_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
