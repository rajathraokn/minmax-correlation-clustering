import CorrelationClustering.AstraDevicePreface

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem preface_move (three four s t : Tape) : ∀ (B L : List Bool),
    drive preface (3 * B.length + 1) (PrefacePC.move, protect L s, protect B t, three, four) =
      some (PrefacePC.halt, protect (B.reverse ++ L) s, t, three, four) := by
  intro B L
  induction B generalizing L with
  | nil => rfl
  | cons b B ih =>
    have h1 : drive preface 3 (PrefacePC.move, protect L s, protect (b :: B) t, three, four) =
        some (PrefacePC.move, protect (b :: L) s, protect B t, three, four) := rfl
    have h := preface_seq h1 (ih (b :: L))
    have hl : (b :: B).length = B.length + 1 := rfl
    have hc : 3 * (b :: B).length + 1 = 3 + (3 * B.length + 1) := by omega
    have e : (b :: B).reverse ++ L = B.reverse ++ b :: L := by simp [List.reverse_cons]
    rw [hc, e]
    exact h

#print axioms preface_move
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem preface_run (x B t v : Tape) :
    Stops preface (PrefacePC.s0, [], protect B t, x, v)
      (PrefacePC.halt, protect B.reverse (protect (false :: x).reverse []), t, x, v)
      (4 * x.length + 3 * B.length + 6) := by
  have h1 : drive preface 3 (PrefacePC.s0, [], protect B t, x, v) =
      some (PrefacePC.scan, protect [false] [], protect B t, x, protect [] v) := rfl
  have h2 := preface_scan (protect B t) [] v x [false] []
  simp only [List.append_nil] at h2
  have h3 : drive preface 1
      (PrefacePC.scan, protect (x.reverse ++ [false]) [], protect B t, [], protect x.reverse v) =
      some (PrefacePC.back, protect (x.reverse ++ [false]) [], protect B t, [], protect x.reverse v) :=
    rfl
  have h4 := preface_back (protect B t) v x.reverse (protect (x.reverse ++ [false]) []) []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h4
  have h5 := preface_move x v (protect (x.reverse ++ [false]) []) t B []
  simp only [List.append_nil] at h5
  have H := preface_seq (preface_seq (preface_seq (preface_seq h1 h2) h3) h4) h5
  rw [show 4 * x.length + 3 * B.length + 6
      = 3 + 2 * x.length + 1 + (2 * x.length + 1) + (3 * B.length + 1) by omega,
    List.reverse_cons]
  exact ⟨H, rfl⟩

#print axioms preface_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
