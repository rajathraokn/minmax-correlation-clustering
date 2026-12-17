import CorrelationClustering.AstraDeviceCensusRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem census_correct (ds : List (Tape × Tape)) (w t z v : Tape) :
    Stops census (CensusPC.ini, [], censusRows ds (protect w t), z, v)
      (CensusPC.fin, unary w.length, unary ds.length ++ false :: censusRows ds (protect w t), z, v)
      (2 * csCost ds + 6 * w.length + ds.length + 6) := by
  have h0 : ∀ s c d : Tape, drive census 1 (CensusPC.ini, [], s, c, d)
      = some (CensusPC.scn, [], s, false :: c, false :: d) := fun _ _ _ => rfl
  have h1 : ∀ a u c d : Tape, drive census 1 (CensusPC.scn, a, false :: u, c, d)
      = some (CensusPC.w0, a, u, c, false :: d) := fun _ _ _ _ => rfl
  have h2 : ∀ a u c d : Tape, drive census 1 (CensusPC.w0, a, false :: u, c, d)
      = some (CensusPC.u0, a, false :: u, c, d) := fun _ _ _ _ => rfl
  have h3 : ∀ a u c d : Tape, drive census 1 (CensusPC.u0, a, u, c, false :: d)
      = some (CensusPC.bak, a, false :: u, c, d) := fun _ _ _ _ => rfl
  have h4 : ∀ a u c d : Tape, drive census 1 (CensusPC.bak, a, u, c, false :: d)
      = some (CensusPC.cnt, a, false :: u, c, d) := fun _ _ _ _ => rfl
  have h5 : ∀ a u c d : Tape, drive census 1 (CensusPC.cnt, a, u, false :: c, d)
      = some (CensusPC.fin, a, u, c, d) := fun _ _ _ _ => rfl
  refine ⟨?_, rfl⟩
  exact cs_cat (cs_cat (cs_cat (cs_cat (cs_cat (cs_cat (cs_cat (cs_cat (cs_cat (cs_cat
    (h0 _ _ _) (cs_rows ds _ _ _ _) rfl) (h1 _ _ _ _) rfl) (cs_sw w _ _ _ _) rfl)
    (h2 _ _ _ _) rfl) (cs_rw w _ _ _) rfl) (h3 _ _ _ _) rfl) (cs_back ds _ _ _ _) rfl)
    (h4 _ _ _ _) rfl) (cs_xfer ds.length _ _ _ _) rfl) (h5 _ _ _ _) (by omega)

#print axioms census_correct
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
