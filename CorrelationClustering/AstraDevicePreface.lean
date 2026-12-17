import CorrelationClustering.AstraDeviceChildFromPassBlocks

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

-- Claude Code Opus 5.5 template writer, adapted to explicit induction.
inductive PrefacePC
  | s0 | s1 | s2 | scan | tag | back | back1 | move | move1 | move2 | halt
  deriving DecidableEq, Fintype

def preface : Table PrefacePC := fun q r =>
  match q, r with
  | .s0, _ => some (.s1, .push false, .stay, .stay, .push false)
  | .s1, _ => some (.s2, .push false, .stay, .stay, .stay)
  | .s2, _ => some (.scan, .push true, .stay, .stay, .stay)
  | .scan, (_, _, some b, _) => some (.tag, .push b, .stay, .pop, .push b)
  | .scan, (_, _, none, _) => some (.back, .stay, .stay, .stay, .stay)
  | .tag, _ => some (.scan, .push true, .stay, .stay, .push true)
  | .back, (_, _, _, some true) => some (.back1, .stay, .stay, .stay, .pop)
  | .back, (_, _, _, some false) => some (.move, .push false, .stay, .stay, .pop)
  | .back1, (_, _, _, some b) => some (.back, .stay, .stay, .push b, .pop)
  | .move, (_, some true, _, _) => some (.move1, .stay, .pop, .stay, .stay)
  | .move, (_, some false, _, _) => some (.halt, .stay, .pop, .stay, .stay)
  | .move1, (_, some b, _, _) => some (.move2, .push b, .pop, .stay, .stay)
  | .move2, _ => some (.move, .push true, .stay, .stay, .stay)
  | _, _ => none

theorem preface_seq {i j : ℕ} {c d e : Config PrefacePC}
    (h1 : drive preface i c = some d) (h2 : drive preface j d = some e) :
    drive preface (i + j) c = some e := by
  exact (drive_join preface h1 j).trans h2

#print axioms preface_seq
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem preface_scan (two s v : Tape) : ∀ (x L K : List Bool),
    drive preface (2 * x.length) (PrefacePC.scan, protect L s, two, x, protect K v) =
      some (PrefacePC.scan, protect (x.reverse ++ L) s, two, [], protect (x.reverse ++ K) v) := by
  intro x L K
  induction x generalizing L K with
  | nil => rfl
  | cons b x ih =>
    have h1 : drive preface 2 (PrefacePC.scan, protect L s, two, b :: x, protect K v) =
        some (PrefacePC.scan, protect (b :: L) s, two, x, protect (b :: K) v) := rfl
    have h := preface_seq h1 (ih (b :: L) (b :: K))
    have hl : (b :: x).length = x.length + 1 := rfl
    have hc : 2 * (b :: x).length = 2 + 2 * x.length := by omega
    have e1 : (b :: x).reverse ++ L = x.reverse ++ b :: L := by simp [List.reverse_cons]
    have e2 : (b :: x).reverse ++ K = x.reverse ++ b :: K := by simp [List.reverse_cons]
    rw [hc, e1, e2]
    exact h

#print axioms preface_scan
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem preface_back (two v : Tape) : ∀ (K : List Bool) (one three : Tape),
    drive preface (2 * K.length + 1) (PrefacePC.back, one, two, three, protect K v) =
      some (PrefacePC.move, protect [] one, two, K.reverse ++ three, v) := by
  intro K one three
  induction K generalizing three with
  | nil => rfl
  | cons k K ih =>
    have h1 : drive preface 2 (PrefacePC.back, one, two, three, protect (k :: K) v) =
        some (PrefacePC.back, one, two, k :: three, protect K v) := rfl
    have h := preface_seq h1 (ih (k :: three))
    have hl : (k :: K).length = K.length + 1 := rfl
    have hc : 2 * (k :: K).length + 1 = 2 + (2 * K.length + 1) := by omega
    have e : (k :: K).reverse ++ three = K.reverse ++ k :: three := by simp [List.reverse_cons]
    rw [hc, e]
    exact h

#print axioms preface_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
