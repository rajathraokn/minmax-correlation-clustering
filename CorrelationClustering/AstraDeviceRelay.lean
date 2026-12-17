import CorrelationClustering.AstraDeviceCensusRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

-- Claude Code Opus 5.5 relay, generalized to preserve an arbitrary first-stack suffix.
inductive RelayPC
  | start | rtag | rbit | wfst | wtag | wbit | halt
  deriving DecidableEq, Fintype

def relay : Table RelayPC
  | .start, (some true, _, _, _) => some (.rbit, .pop, .push false, .stay, .stay)
  | .start, (some false, _, _, _) => some (.wfst, .pop, .push false, .stay, .stay)
  | .rtag, (some true, _, _, _) => some (.rbit, .pop, .push true, .stay, .stay)
  | .rtag, (some false, _, _, _) => some (.wfst, .pop, .push true, .stay, .stay)
  | .rbit, (some b, _, _, _) => some (.rtag, .pop, .push b, .push b, .stay)
  | .wfst, (_, some true, _, _) => some (.wbit, .stay, .pop, .stay, .push false)
  | .wfst, (_, some false, _, _) => some (.halt, .stay, .pop, .stay, .push false)
  | .wtag, (_, some true, _, _) => some (.wbit, .stay, .pop, .stay, .push true)
  | .wtag, (_, some false, _, _) => some (.halt, .stay, .pop, .stay, .push true)
  | .wbit, (_, some b, _, _) => some (.wtag, .stay, .pop, .stay, .push b)
  | _, _ => none

theorem relay_read (a : Tape) (w u r a3 a4 : Tape) (b : Bool) :
    drive relay (2 * w.length + 1) (RelayPC.rtag, protect w a, b :: protect u r, a3, a4) =
      some (RelayPC.wfst, a, protect (w.reverse ++ b :: u) r, w.reverse ++ a3, a4) := by
  induction w generalizing b u a3 with
  | nil => rfl
  | cons c w ih =>
    have h2 : drive relay 2 (RelayPC.rtag, protect (c :: w) a, b :: protect u r, a3, a4) =
        some (RelayPC.rtag, protect w a, c :: protect (b :: u) r, c :: a3, a4) := rfl
    have hl : (c :: w).length = w.length + 1 := rfl
    have e : 2 * (c :: w).length + 1 = 2 + (2 * w.length + 1) := by omega
    have e1 : (c :: w).reverse ++ b :: u = w.reverse ++ c :: b :: u := by simp
    have e2 : (c :: w).reverse ++ a3 = w.reverse ++ c :: a3 := by simp
    rw [e, drive_join relay h2, e1, e2]
    exact ih _ _ _

#print axioms relay_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem relay_scan (a : Tape) (w t z v : Tape) :
    drive relay (2 * w.length + 1) (RelayPC.start, protect w a, t, z, v) =
      some (RelayPC.wfst, a, protect w.reverse t, w.reverse ++ z, v) := by
  cases w with
  | nil => rfl
  | cons c w =>
    have h2 : drive relay 2 (RelayPC.start, protect (c :: w) a, t, z, v) =
        some (RelayPC.rtag, protect w a, c :: protect [] t, c :: z, v) := rfl
    have hl : (c :: w).length = w.length + 1 := rfl
    have e : 2 * (c :: w).length + 1 = 2 + (2 * w.length + 1) := by omega
    have e1 : (c :: w).reverse ++ z = w.reverse ++ c :: z := by simp
    have e2 : (c :: w).reverse = w.reverse ++ [c] := by simp
    rw [e, drive_join relay h2, e1, e2]
    exact relay_read a w [] t (c :: z) v c

#print axioms relay_scan
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
