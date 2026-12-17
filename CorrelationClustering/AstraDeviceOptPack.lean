import CorrelationClustering.AstraDeviceSplitMasks

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/- Claude Code Fable 5.2 supplied this controller and the option packing proofs. -/

inductive OptPackPC where
  | s0 | hdF | wF | wF1 | wF2 | wF3 | wE | hdR | wR | wR1 | wR2 | wR3
  | zr | zr1 | zr2 | d1 | c4 | c4a | d2 | c2 | c2a | fin
  deriving DecidableEq, Fintype

def optPack : Table OptPackPC := fun q tp =>
  match tp with
  | (h1, h2, _, h4) =>
    (match q with
    | .s0 => some (.hdF, .stay, .push false, .push false, .push false)
    | .hdF => (match h1 with
      | some true => some (.wF, .pop, .push true, .stay, .stay)
      | some false => some (.zr, .pop, .stay, .stay, .stay)
      | none => none)
    | .wF => (match h1 with
      | some true => some (.wF1, .pop, .stay, .push true, .push true)
      | some false => some (.wE, .pop, .stay, .push false, .stay)
      | none => none)
    | .wF1 => (match h1 with
      | some _ => some (.wF2, .stay, .stay, .push true, .push true)
      | none => none)
    | .wF2 => (match h1 with
      | some b => some (.wF3, .pop, .stay, .push b, .stay)
      | none => none)
    | .wF3 => some (.wF, .stay, .stay, .push true, .stay)
    | .wE => some (.hdR, .stay, .stay, .push true, .stay)
    | .hdR => (match h1 with
      | some true => some (.wR, .pop, .push true, .stay, .stay)
      | some false => some (.zr, .pop, .stay, .stay, .stay)
      | none => none)
    | .wR => (match h1 with
      | some true => some (.wR1, .pop, .stay, .push true, .stay)
      | some false => some (.wE, .pop, .stay, .push false, .stay)
      | none => none)
    | .wR1 => (match h1 with
      | some _ => some (.wR2, .stay, .stay, .push true, .stay)
      | none => none)
    | .wR2 => (match h1 with
      | some b => some (.wR3, .pop, .stay, .push b, .stay)
      | none => none)
    | .wR3 => some (.wR, .stay, .stay, .push true, .stay)
    | .zr => (match h1 with
      | some true => some (.zr1, .pop, .stay, .stay, .stay)
      | some false => some (.d1, .pop, .stay, .push false, .stay)
      | none => none)
    | .zr1 => (match h1 with
      | some b => some (.zr2, .pop, .stay, .push b, .stay)
      | none => none)
    | .zr2 => some (.zr, .stay, .stay, .push true, .stay)
    | .d1 => some (.c4, .stay, .stay, .push true, .stay)
    | .c4 => (match h4 with
      | some true => some (.c4a, .stay, .stay, .push true, .pop)
      | some false => some (.d2, .stay, .stay, .push false, .pop)
      | none => none)
    | .c4a => some (.c4, .stay, .stay, .push true, .stay)
    | .d2 => some (.c2, .stay, .stay, .push true, .stay)
    | .c2 => (match h2 with
      | some true => some (.c2a, .stay, .pop, .push true, .stay)
      | some false => some (.fin, .stay, .pop, .stay, .stay)
      | none => none)
    | .c2a => some (.c2, .stay, .stay, .push true, .stay)
    | .fin => none)

def opackMarked : List Tape → Tape → Tape
  | [], r => false :: r
  | x :: xs, r => true :: protect x (opackMarked xs r)

def opackFlat : List Tape → Tape → Tape
  | [], r => r
  | x :: xs, r => protect x (opackFlat xs r)

def opackWidth : List Tape → Nat
  | [] => 0
  | x :: _ => List.length x

def opackSum : List Tape → Nat
  | [] => 0
  | x :: xs => List.length x + opackSum xs

def opackTag : Tape → Tape → Tape
  | [], s => s
  | e :: l, s => opackTag l (true :: e :: s)

theorem opack_trans (c d e : Config OptPackPC) (i j : Nat)
    (h1 : drive optPack i c = some d) (h2 : drive optPack j d = some e) :
    drive optPack (i + j) c = some e := by
  exact (drive_join optPack h1 j).trans h2

theorem opack_cast (c d : Config OptPackPC) (i j : Nat) (e : j = i)
    (h : drive optPack i c = some d) : drive optPack j c = some d := by
  subst e
  exact h

theorem opack_init (r t2 s4 : Tape) :
    drive optPack 1 (OptPackPC.s0, r, t2, [], s4)
      = some (OptPackPC.hdF, r, false :: t2, [false], false :: s4) := by rfl

theorem opack_hdF_word (r t2 s s4 : Tape) :
    drive optPack 1 (OptPackPC.hdF, true :: r, t2, s, s4)
      = some (OptPackPC.wF, r, true :: t2, s, s4) := by rfl

theorem opack_hdF_end (r t2 s s4 : Tape) :
    drive optPack 1 (OptPackPC.hdF, false :: r, t2, s, s4)
      = some (OptPackPC.zr, r, t2, s, s4) := by rfl

theorem opack_wF_bit (b : Bool) (r t2 s s4 : Tape) :
    drive optPack 4 (OptPackPC.wF, true :: b :: r, t2, s, s4)
      = some (OptPackPC.wF, r, t2, true :: b :: true :: true :: s, true :: true :: s4) := by rfl

theorem opack_wF_end (r t2 s s4 : Tape) :
    drive optPack 2 (OptPackPC.wF, false :: r, t2, s, s4)
      = some (OptPackPC.hdR, r, t2, true :: false :: s, s4) := by rfl

theorem opack_hdR_word (r t2 s s4 : Tape) :
    drive optPack 1 (OptPackPC.hdR, true :: r, t2, s, s4)
      = some (OptPackPC.wR, r, true :: t2, s, s4) := by rfl

theorem opack_hdR_end (r t2 s s4 : Tape) :
    drive optPack 1 (OptPackPC.hdR, false :: r, t2, s, s4)
      = some (OptPackPC.zr, r, t2, s, s4) := by rfl

theorem opack_wR_bit (b : Bool) (r t2 s s4 : Tape) :
    drive optPack 4 (OptPackPC.wR, true :: b :: r, t2, s, s4)
      = some (OptPackPC.wR, r, t2, true :: b :: true :: true :: s, s4) := by rfl

theorem opack_wR_end (r t2 s s4 : Tape) :
    drive optPack 2 (OptPackPC.wR, false :: r, t2, s, s4)
      = some (OptPackPC.hdR, r, t2, true :: false :: s, s4) := by rfl

theorem opack_z_bit (b : Bool) (r t2 s s4 : Tape) :
    drive optPack 3 (OptPackPC.zr, true :: b :: r, t2, s, s4)
      = some (OptPackPC.zr, r, t2, true :: b :: s, s4) := by rfl

theorem opack_z_end (r t2 s s4 : Tape) :
    drive optPack 2 (OptPackPC.zr, false :: r, t2, s, s4)
      = some (OptPackPC.c4, r, t2, true :: false :: s, s4) := by rfl

theorem opack_c4_bit (r t2 s s4 : Tape) :
    drive optPack 2 (OptPackPC.c4, r, t2, s, true :: s4)
      = some (OptPackPC.c4, r, t2, true :: true :: s, s4) := by rfl

theorem opack_c4_end (r t2 s s4 : Tape) :
    drive optPack 2 (OptPackPC.c4, r, t2, s, false :: s4)
      = some (OptPackPC.c2, r, t2, true :: false :: s, s4) := by rfl

theorem opack_c2_bit (r s s2 s4 : Tape) :
    drive optPack 2 (OptPackPC.c2, r, true :: s2, s, s4)
      = some (OptPackPC.c2, r, s2, true :: true :: s, s4) := by rfl

theorem opack_c2_end (r s s2 s4 : Tape) :
    drive optPack 1 (OptPackPC.c2, r, false :: s2, s, s4)
      = some (OptPackPC.fin, r, s2, s, s4) := by rfl

theorem opack_rep_comm (n : Nat) (s : Tape) :
    unary n ++ (true :: s) = true :: (unary n ++ s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons true) ih

theorem opack_unary_two (m : Nat) (s : Tape) :
    unary m ++ (true :: true :: s) = unary (m + 2) ++ s := by
  exact (opack_rep_comm m (true :: s)).trans (congrArg (List.cons true) (opack_rep_comm m s))

theorem opack_tag_rev (l m u : Tape) :
    opackTag l (protect m u) = protect (List.reverse l ++ m) u := by
  induction l generalizing m with
  | nil => rfl
  | cons e l ih =>
    have h := ih (e :: m)
    have e2 : List.reverse (e :: l) ++ m = List.reverse l ++ (e :: m) := by simp
    rw [e2]
    exact h

theorem opack_tag_unary (k : Nat) (m u : Tape) :
    opackTag (unary k) (protect m u) = protect (unary k ++ m) u := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have h := ih (true :: m)
    rw [opack_rep_comm] at h
    exact h

theorem opack_tag_protect (x u s : Tape) :
    opackTag (protect x u) s = opackTag u (opackTag (protect x []) s) := by
  induction x generalizing s with
  | nil => rfl
  | cons b x ih => exact ih (true :: b :: true :: true :: s)

#print axioms opack_trans
#print axioms opack_cast
#print axioms opack_init
#print axioms opack_hdF_word
#print axioms opack_hdF_end
#print axioms opack_wF_bit
#print axioms opack_wF_end
#print axioms opack_hdR_word
#print axioms opack_hdR_end
#print axioms opack_wR_bit
#print axioms opack_wR_end
#print axioms opack_z_bit
#print axioms opack_z_end
#print axioms opack_c4_bit
#print axioms opack_c4_end
#print axioms opack_c2_bit
#print axioms opack_c2_end
#print axioms opack_rep_comm
#print axioms opack_unary_two
#print axioms opack_tag_rev
#print axioms opack_tag_unary
#print axioms opack_tag_protect
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
