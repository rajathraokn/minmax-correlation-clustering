import CorrelationClustering.AstraDeviceSplitMasks

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/- Claude Code Opus 5.5 supplied this controller and the loop proofs. -/

inductive HalvesPC where
  | start
  | test
  | pairA
  | pairB
  | back
  | done
  deriving DecidableEq, Fintype

-- stack one: unary input, stack three: output, stack four: halving buffer
def halves : Table HalvesPC := fun q h =>
  match q, h with
  | .start, _ => some (.test, .push true, .stay, .stay, .push false)
  | .test, (some true, _, _, _) => some (.pairA, .stay, .stay, .push false, .stay)
  | .test, (some false, _, _, _) => some (.done, .pop, .stay, .stay, .pop)
  | .pairA, (some true, _, _, _) => some (.pairB, .pop, .stay, .stay, .stay)
  | .pairA, (some false, _, _, _) => some (.back, .stay, .stay, .stay, .stay)
  | .pairB, (some true, _, _, _) => some (.pairA, .pop, .stay, .stay, .push true)
  | .pairB, (some false, _, _, _) => some (.back, .stay, .stay, .stay, .stay)
  | .back, (_, _, _, some true) => some (.back, .push true, .stay, .stay, .pop)
  | .back, (_, _, _, some false) => some (.test, .stay, .stay, .stay, .stay)
  | _, _ => none

theorem halves_step_done (x t z w : Tape) :
    step halves (HalvesPC.done, x, t, z, w) = none := by
  rfl

theorem halves_seq (i j : Nat) (c d e : Config HalvesPC)
    (h1 : drive halves i c = some d) (h2 : drive halves j d = some e) :
    drive halves (i + j) c = some e := by
  rw [drive_join halves h1 j]
  exact h2

theorem halves_cons (j : Nat) (c d e : Config HalvesPC)
    (h1 : drive halves 1 c = some d) (h2 : drive halves j d = some e) :
    drive halves (j + 1) c = some e := by
  rw [Nat.add_comm j 1]
  exact halves_seq 1 j c d e h1 h2

theorem halves_unary_snoc (k : Nat) (r : Tape) :
    unary (k + 1) ++ r = unary k ++ true :: r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show true :: (unary (k + 1) ++ r) = true :: (unary k ++ true :: r)
    rw [ih]

theorem halves_rep_snoc (s : Nat) (z : Tape) :
    List.replicate (s + 1) false ++ z = List.replicate s false ++ false :: z := by
  induction s with
  | zero => rfl
  | succ s ih =>
    show false :: (List.replicate (s + 1) false ++ z)
      = false :: (List.replicate s false ++ false :: z)
    rw [ih]

theorem halves_unary_two (k : Nat) (r : Tape) :
    unary (2 * (k + 1)) ++ r = true :: true :: (unary (2 * k) ++ r) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
  rfl

theorem halves_scan (k j : Nat) (rest t z w : Tape) :
    drive halves (2 * k) (HalvesPC.pairA, unary (2 * k) ++ rest, t, z, unary j ++ w) =
      some (HalvesPC.pairA, rest, t, z, unary (j + k) ++ w) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have s1 : drive halves 2 (HalvesPC.pairA, unary (2 * (k + 1)) ++ rest, t, z, unary j ++ w) =
        some (HalvesPC.pairA, unary (2 * k) ++ rest, t, z, unary (j + 1) ++ w) := by
      rw [halves_unary_two k rest]
      rfl
    have h := halves_seq _ _ _ _ _ s1 (ih (j + 1))
    rw [show 2 + 2 * k = 2 * (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega] at h
    exact h

theorem halves_scan_full (m : Nat) (a t z v : Tape) :
    drive halves (m + 1) (HalvesPC.pairA, unary m ++ false :: a, t, z, false :: v) =
      some (HalvesPC.back, false :: a, t, z, unary (m / 2) ++ false :: v) := by
  obtain ⟨q, rfl | rfl⟩ : ∃ q, m = 2 * q ∨ m = 2 * q + 1 := ⟨m / 2, by omega⟩
  · have h1 := halves_scan q 0 (false :: a) t z (false :: v)
    rw [Nat.zero_add] at h1
    have h2 : drive halves 1 (HalvesPC.pairA, false :: a, t, z, unary q ++ false :: v) =
        some (HalvesPC.back, false :: a, t, z, unary q ++ false :: v) := by
      rfl
    rw [show 2 * q / 2 = q by omega]
    exact halves_seq _ _ _ _ _ h1 h2
  · have h1 := halves_scan q 0 (true :: false :: a) t z (false :: v)
    rw [Nat.zero_add] at h1
    have h2 : drive halves 2 (HalvesPC.pairA, true :: false :: a, t, z, unary q ++ false :: v) =
        some (HalvesPC.back, false :: a, t, z, unary q ++ false :: v) := by
      rfl
    rw [show (2 * q + 1) / 2 = q by omega, halves_unary_snoc (2 * q) (false :: a),
      show 2 * q + 1 + 1 = 2 * q + 2 by omega]
    exact halves_seq _ _ _ _ _ h1 h2

theorem halves_ret (k : Nat) (x t z w : Tape) :
    drive halves k (HalvesPC.back, x, t, z, unary k ++ w) =
      some (HalvesPC.back, unary k ++ x, t, z, w) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have s1 : drive halves 1 (HalvesPC.back, x, t, z, unary (k + 1) ++ w) =
        some (HalvesPC.back, true :: x, t, z, unary k ++ w) := by
      rfl
    rw [halves_unary_snoc k x]
    exact halves_cons _ _ _ _ s1 (ih (true :: x))

theorem halves_round (m : Nat) (hm : 0 < m) (a t z v : Tape) :
    drive halves (m + m / 2 + 3) (HalvesPC.test, unary m ++ false :: a, t, z, false :: v) =
      some (HalvesPC.test, unary (m / 2) ++ false :: a, t, false :: z, false :: v) := by
  have s1 : drive halves 1 (HalvesPC.test, unary m ++ false :: a, t, z, false :: v) =
      some (HalvesPC.pairA, unary m ++ false :: a, t, false :: z, false :: v) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rfl
  have s2 := halves_scan_full m a t (false :: z) v
  have s3 := halves_ret (m / 2) (false :: a) t (false :: z) (false :: v)
  have s4 : drive halves 1
      (HalvesPC.back, unary (m / 2) ++ false :: a, t, false :: z, false :: v) =
      some (HalvesPC.test, unary (m / 2) ++ false :: a, t, false :: z, false :: v) := by
    rfl
  have h := halves_seq _ _ _ _ _ (halves_seq _ _ _ _ _ (halves_seq _ _ _ _ _ s1 s2) s3) s4
  rw [show m + m / 2 + 3 = 1 + (m + 1) + m / 2 + 1 by omega]
  exact h

theorem halves_finish (a t z v : Tape) :
    drive halves 1 (HalvesPC.test, unary 0 ++ false :: a, t, z, false :: v) =
      some (HalvesPC.done, a, t, List.replicate (Nat.size 0) false ++ z, v) := by
  rw [Nat.size_zero]
  rfl

theorem halves_loop (N : Nat) (a t v z : Tape) (m : Nat) (hm : m ≤ N) :
    ∃ i ≤ 6 * m + 4, drive halves i (HalvesPC.test, unary m ++ false :: a, t, z, false :: v) =
      some (HalvesPC.done, a, t, List.replicate m.size false ++ z, v) := by
  induction N generalizing z m with
  | zero =>
    have h0 : m = 0 := by omega
    subst h0
    exact ⟨1, by omega, halves_finish a t z v⟩
  | succ N ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      exact ⟨1, by omega, halves_finish a t z v⟩
    · obtain ⟨i, hi, hd⟩ := ih (false :: z) (m / 2) (by omega)
      refine ⟨m + m / 2 + 3 + i, by omega, ?_⟩
      rw [halves_seq _ _ _ _ _ (halves_round m hpos a t z v) hd, size_half m hpos,
        halves_rep_snoc (Nat.size (m / 2)) z]

theorem halves_correct (n : Nat) (a t z v : Tape) :
    ∃ i ≤ 12 * (n + 2), Stops halves (HalvesPC.start, unary n ++ (false :: a), t, z, v)
      (HalvesPC.done, a, t, List.replicate (n + 1).size false ++ z, v) i := by
  obtain ⟨i, hi, hd⟩ := halves_loop (n + 1) a t v z (n + 1) (Nat.le_refl _)
  have s0 : drive halves 1 (HalvesPC.start, unary n ++ false :: a, t, z, v) =
      some (HalvesPC.test, unary (n + 1) ++ false :: a, t, z, false :: v) := by
    rfl
  refine ⟨1 + i, by omega, ?_⟩
  exact ⟨halves_seq 1 i _ _ _ s0 hd, halves_step_done a t _ v⟩

#print axioms halves_step_done
#print axioms halves_seq
#print axioms halves_cons
#print axioms halves_unary_snoc
#print axioms halves_rep_snoc
#print axioms halves_unary_two
#print axioms halves_scan
#print axioms halves_scan_full
#print axioms halves_ret
#print axioms halves_round
#print axioms halves_finish
#print axioms halves_loop
#print axioms halves_correct
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
