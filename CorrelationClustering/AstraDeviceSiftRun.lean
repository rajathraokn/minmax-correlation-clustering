import CorrelationClustering.AstraDeviceSiftForward

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem sift_bwd {α : Type*} (key : α → Tape) (keep : α → Bool) (s1 s2 v : Tape) (xs : List α)
    (s3 : Tape) (ws : List α) :
    ∃ n : ℕ, n ≤ 5 * (xs.length + (xs.map (fun x => (key x).length)).sum) ∧
      drive sift n (SiftPC.emit, s1, s2, siftPile key (xs.filter keep) s3,
        siftSelected key ws v) =
        some (SiftPC.emit, s1, s2, s3, siftSelected key (xs.filter keep ++ ws) v) := by
  induction xs generalizing s3 with
  | nil => exact ⟨0,Nat.zero_le _,rfl⟩
  | cons x xs ih =>
    cases hk : keep x with
    | false =>
      obtain ⟨n,hn,h⟩ := ih s3
      simp only [List.filter_cons,hk,Bool.false_eq_true,if_false,List.map_cons,List.sum_cons,List.length_cons]
      exact ⟨n,by omega,h⟩
    | true =>
      obtain ⟨n,hn,h⟩ := ih (true :: protect (key x) s3)
      simp only [List.filter_cons,hk,if_true,List.map_cons,List.sum_cons,List.length_cons]
      refine ⟨n+(3*(key x).length+1+1),by omega,?_⟩
      exact (drive_join _ h _).trans (sift_return (key x) s1 s2 s3
        (siftSelected key (xs.filter keep ++ ws) v))

#print axioms sift_bwd
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem sift_run {α : Type*} (key : α → Tape) (keep : α → Bool) (xs : List α) (a t z v : Tape) :
    ∃ n : ℕ, n ≤ 30 * (1 + xs.length + (xs.map (fun x => (key x).length)).sum) ∧
      drive sift n (SiftPC.start, unary xs.length ++ (false :: a), protect (xs.map keep) t, z,
        siftWords key xs v) =
        some (SiftPC.done, a, t, z, siftSelected key (xs.filter keep) v) := by
  obtain ⟨n,hn,h⟩ := sift_fwd key keep a t v xs (false::z)
  obtain ⟨m,hm,g⟩ := sift_bwd key keep a t v xs (false::z) []
  rw [List.append_nil] at g
  refine ⟨n+(m+1)+1,by omega,?_⟩
  exact (drive_join _ h (m+1)).trans ((drive_join _ g 1).trans rfl)

#print axioms sift_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
