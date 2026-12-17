import CorrelationClustering.AstraDeviceCensusRestore

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem cs_rows (ds : List (Tape × Tape)) (t a c d : Tape) :
    drive census (csCost ds) (CensusPC.scn, a, censusRows ds t, c, d)
      = some (CensusPC.scn, a, false :: t, csTally ds.length c, csStashRows ds d) := by
  induction ds generalizing c d with
  | nil => rfl
  | cons p ds ih =>
    rcases p with ⟨x, y⟩
    have h1 : drive census 1 (CensusPC.scn, a, censusRows ((x, y) :: ds) t, c, d)
        = some (CensusPC.x0, a, protect x (protect y (censusRows ds t)), true :: c, false :: d) := rfl
    have h2 : ∀ u e : Tape, drive census 1 (CensusPC.x0, a, false :: u, true :: c, e)
        = some (CensusPC.y0, a, u, true :: c, false :: e) := fun _ _ => rfl
    have h3 : ∀ u e : Tape, drive census 1 (CensusPC.y0, a, false :: u, true :: c, e)
        = some (CensusPC.scn, a, u, true :: c, true :: e) := fun _ _ => rfl
    exact cs_cat (cs_cat (cs_cat (cs_cat (cs_cat h1 (cs_sx x _ a _ _) rfl) (h2 _ _) rfl)
      (cs_sy y _ a _ _) rfl) (h3 _ _) rfl)
      (ih (true :: c) (true :: csStash y (false :: csStash x (false :: d))))
      (by have e : csCost ((x, y) :: ds) = 3 * x.length + 3 * y.length + 3 + csCost ds := rfl; omega)

#print axioms cs_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem cs_back (ds : List (Tape × Tape)) (t a c d : Tape) :
    drive census (csCost ds) (CensusPC.bak, a, false :: t, c, csStashRows ds d)
      = some (CensusPC.bak, a, censusRows ds t, c, d) := by
  induction ds generalizing d with
  | nil => rfl
  | cons p ds ih =>
    rcases p with ⟨x, y⟩
    have h1 : ∀ u e : Tape, drive census 1 (CensusPC.bak, a, u, c, true :: e)
        = some (CensusPC.p0, a, false :: u, c, e) := fun _ _ => rfl
    have h2 : ∀ u e : Tape, drive census 1 (CensusPC.p0, a, u, c, false :: e)
        = some (CensusPC.q0, a, false :: u, c, e) := fun _ _ => rfl
    have h3 : drive census 1 (CensusPC.q0, a, protect x (protect y (censusRows ds t)), c, false :: d)
        = some (CensusPC.bak, a, censusRows ((x, y) :: ds) t, c, d) := rfl
    exact cs_cat (cs_cat (cs_cat (cs_cat (cs_cat
      (ih (true :: csStash y (false :: csStash x (false :: d)))) (h1 _ _) rfl)
      (cs_ry y _ a c _) rfl) (h2 _ _) rfl) (cs_rx x _ a c _) rfl) h3
      (by have e : csCost ((x, y) :: ds) = 3 * x.length + 3 * y.length + 3 + csCost ds := rfl; omega)

#print axioms cs_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem cs_xfer (n : Nat) (a u c d : Tape) :
    drive census n (CensusPC.cnt, a, u, csTally n c, d)
      = some (CensusPC.cnt, a, unary n ++ u, c, d) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h : drive census 1 (CensusPC.cnt, a, unary n ++ u, true :: c, d)
        = some (CensusPC.cnt, a, unary (n + 1) ++ u, c, d) := rfl
    exact cs_cat (ih (true :: c)) h rfl

#print axioms cs_xfer
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
