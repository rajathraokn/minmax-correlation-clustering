import CorrelationClustering.AstraDeviceOptPack

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem opack_wordR (x : Tape) (r t2 s s4 : Tape) :
    drive optPack (4 * List.length x + 2) (OptPackPC.wR, protect x r, t2, s, s4)
      = some (OptPackPC.hdR, r, t2, opackTag (protect x []) s, s4) := by
  induction x generalizing s with
  | nil => exact opack_wR_end r t2 s s4
  | cons b x ih =>
    have h := opack_trans _ _ _ _ _ (opack_wR_bit b (protect x r) t2 s s4)
      (ih (true :: b :: true :: true :: s))
    have eL : List.length (b :: x) = List.length x + 1 := rfl
    exact opack_cast _ _ _ _ (by omega) h

theorem opack_wordF (x : Tape) (r t2 s s4 : Tape) :
    drive optPack (4 * List.length x + 2) (OptPackPC.wF, protect x r, t2, s, s4)
      = some (OptPackPC.hdR, r, t2, opackTag (protect x []) s,
          unary (2 * List.length x) ++ s4) := by
  induction x generalizing s s4 with
  | nil => exact opack_wF_end r t2 s s4
  | cons b x ih =>
    have h := opack_trans _ _ _ _ _ (opack_wF_bit b (protect x r) t2 s s4)
      (ih (true :: b :: true :: true :: s) (true :: true :: s4))
    rw [opack_unary_two] at h
    have eL : List.length (b :: x) = List.length x + 1 := rfl
    have e1 : 2 * List.length (b :: x) = 2 * List.length x + 2 := by omega
    rw [e1]
    exact opack_cast _ _ _ _ (by omega) h

theorem opack_scanR (xs : List Tape) (r t2 s s4 : Tape) :
    drive optPack (3 * xs.length + 4 * opackSum xs + 1)
        (OptPackPC.hdR, opackMarked xs r, t2, s, s4)
      = some (OptPackPC.zr, r, unary xs.length ++ t2, opackTag (opackFlat xs []) s, s4) := by
  induction xs generalizing t2 s with
  | nil => exact opack_hdR_end r t2 s s4
  | cons x xs ih =>
    have h1 := opack_hdR_word (protect x (opackMarked xs r)) t2 s s4
    have h2 := opack_wordR x (opackMarked xs r) (true :: t2) s s4
    have h3 := ih (true :: t2) (opackTag (protect x []) s)
    have h := opack_trans _ _ _ _ _ (opack_trans _ _ _ _ _ h1 h2) h3
    have e3 := opack_tag_protect x (opackFlat xs []) s
    rw [opack_rep_comm] at h
    rw [← e3] at h
    have eL : (x :: xs).length = xs.length + 1 := rfl
    have eS : opackSum (x :: xs) = List.length x + opackSum xs := rfl
    exact opack_cast _ _ _ _ (by omega) h

theorem opack_scanF (xs : List Tape) (r t2 s s4 : Tape) :
    drive optPack (3 * xs.length + 4 * opackSum xs + 1)
        (OptPackPC.hdF, opackMarked xs r, t2, s, s4)
      = some (OptPackPC.zr, r, unary xs.length ++ t2, opackTag (opackFlat xs []) s,
          unary (2 * opackWidth xs) ++ s4) := by
  cases xs with
  | nil => exact opack_hdF_end r t2 s s4
  | cons x xs =>
    have h1 := opack_hdF_word (protect x (opackMarked xs r)) t2 s s4
    have h2 := opack_wordF x (opackMarked xs r) (true :: t2) s s4
    have h3 := opack_scanR xs r (true :: t2) (opackTag (protect x []) s)
      (unary (2 * List.length x) ++ s4)
    have h := opack_trans _ _ _ _ _ (opack_trans _ _ _ _ _ h1 h2) h3
    have e3 := opack_tag_protect x (opackFlat xs []) s
    rw [opack_rep_comm] at h
    rw [← e3] at h
    have eL : (x :: xs).length = xs.length + 1 := rfl
    have eS : opackSum (x :: xs) = List.length x + opackSum xs := rfl
    exact opack_cast _ _ _ _ (by omega) h

theorem opack_zrun (y : Tape) (r t2 s s4 : Tape) :
    drive optPack (3 * List.length y + 2) (OptPackPC.zr, protect y r, t2, s, s4)
      = some (OptPackPC.c4, r, t2, true :: false :: opackTag y s, s4) := by
  induction y generalizing s with
  | nil => exact opack_z_end r t2 s s4
  | cons b y ih =>
    have h := opack_trans _ _ _ _ _ (opack_z_bit b (protect y r) t2 s s4)
      (ih (true :: b :: s))
    have eL : List.length (b :: y) = List.length y + 1 := rfl
    exact opack_cast _ _ _ _ (by omega) h

theorem opack_c4run (m : Nat) (r t2 s s4 : Tape) :
    drive optPack (2 * m + 2) (OptPackPC.c4, r, t2, s, unary m ++ (false :: s4))
      = some (OptPackPC.c2, r, t2, true :: false :: opackTag (unary m) s, s4) := by
  induction m generalizing s with
  | zero => exact opack_c4_end r t2 s s4
  | succ m ih =>
    have h := opack_trans _ _ _ _ _ (opack_c4_bit r t2 s (unary m ++ (false :: s4)))
      (ih (true :: true :: s))
    exact opack_cast _ _ _ _ (by omega) h

theorem opack_c2run (m : Nat) (r s s2 s4 : Tape) :
    drive optPack (2 * m + 1) (OptPackPC.c2, r, unary m ++ (false :: s2), s, s4)
      = some (OptPackPC.fin, r, s2, opackTag (unary m) s, s4) := by
  induction m generalizing s with
  | zero => exact opack_c2_end r s s2 s4
  | succ m ih =>
    have h := opack_trans _ _ _ _ _ (opack_c2_bit r s (unary m ++ (false :: s2)) s4)
      (ih (true :: true :: s))
    exact opack_cast _ _ _ _ (by omega) h

theorem opack_recombine (n k : Nat) (z f : Tape) :
    opackTag (unary n) (true :: false :: opackTag (unary k)
        (true :: false :: opackTag (List.reverse z) (opackTag f [false])))
      = protect (unary n ++ (false :: (unary k ++ (false :: (z ++ List.reverse f))))) [] := by
  have e1 : opackTag f [false] = protect (List.reverse f) [] := by
    have h := opack_tag_rev f [] []
    rw [List.append_nil] at h
    exact h
  have e2 : opackTag (List.reverse z) (protect (List.reverse f) [])
      = protect (z ++ List.reverse f) [] := by
    have h := opack_tag_rev (List.reverse z) (List.reverse f) []
    rw [List.reverse_reverse] at h
    exact h
  have e3 : opackTag (unary k) (true :: false :: protect (z ++ List.reverse f) [])
      = protect (unary k ++ (false :: (z ++ List.reverse f))) [] := by
    exact opack_tag_unary k (false :: (z ++ List.reverse f)) []
  have e4 : opackTag (unary n)
        (true :: false :: protect (unary k ++ (false :: (z ++ List.reverse f))) [])
      = protect (unary n ++ (false :: (unary k ++ (false :: (z ++ List.reverse f))))) [] := by
    exact opack_tag_unary n (false :: (unary k ++ (false :: (z ++ List.reverse f)))) []
  rw [e1, e2, e3, e4]

theorem opack_width_le (xs : List Tape) : opackWidth xs ≤ opackSum xs := by
  cases xs with
  | nil => exact Nat.le_refl 0
  | cons x xs => exact Nat.le_add_right (List.length x) (opackSum xs)

theorem opack_cost_bound (xs : List Tape) (z : Tape) :
    7 + 5 * xs.length + 4 * opackSum xs + 3 * List.length z + 4 * opackWidth xs
      ≤ 7 + 5 * xs.length + 8 * opackSum xs + 3 * List.length z := by
  have h := opack_width_le xs
  omega

theorem opt_pack_run (xs : List Tape) (z a t v : Tape) :
    Stops optPack
      (OptPackPC.s0, opackMarked xs (protect (List.reverse z) a), t, [], v)
      (OptPackPC.fin, a, t,
        protect (unary xs.length ++ (false :: (unary (2 * opackWidth xs) ++ (false :: (z ++ List.reverse (opackFlat xs [])))))) [],
        v)
      (7 + 5 * xs.length + 4 * opackSum xs + 3 * List.length z + 4 * opackWidth xs) := by
  have h1 := opack_trans _ _ _ _ _
    (opack_init (opackMarked xs (protect (List.reverse z) a)) t v)
    (opack_scanF xs (protect (List.reverse z) a) (false :: t) [false] (false :: v))
  have h2 := opack_trans _ _ _ _ _ h1 (opack_zrun (List.reverse z) a _ _ _)
  have h3 := opack_trans _ _ _ _ _ h2 (opack_c4run (2 * opackWidth xs) a _ _ v)
  have h4 := opack_trans _ _ _ _ _ h3 (opack_c2run xs.length a _ t v)
  rw [opack_recombine] at h4
  have ez : List.length (List.reverse z) = List.length z := by simp
  refine And.intro (opack_cast _ _ _ _ (by omega) h4) ?_
  rfl

#print axioms opack_wordR
#print axioms opack_wordF
#print axioms opack_scanR
#print axioms opack_scanF
#print axioms opack_zrun
#print axioms opack_c4run
#print axioms opack_c2run
#print axioms opack_recombine
#print axioms opack_width_le
#print axioms opack_cost_bound
#print axioms opt_pack_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
