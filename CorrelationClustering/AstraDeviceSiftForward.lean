import CorrelationClustering.AstraDeviceSift

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem sift_take (w s1 s2 s3 s4 : Tape) :
    drive sift (3 * w.length + 1) (SiftPC.moveT, s1, s2, false :: s3, protect w.reverse s4) =
      some (SiftPC.scan, s1, s2, true :: protect w s3, s4) := by
  have h := sift_move w.reverse [] s1 s2 s3 s4
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h
  exact h

#print axioms sift_take
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem sift_return (w s1 s2 s3 s4 : Tape) :
    drive sift (3 * w.length + 1) (SiftPC.backT, s1, s2, protect w s3, false :: s4) =
      some (SiftPC.emit, s1, s2, s3, true :: protect w.reverse s4) := by
  have h := sift_back w [] s1 s2 s3 s4
  simp only [List.append_nil] at h
  exact h

#print axioms sift_return
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem sift_fwd {α : Type*} (key : α → Tape) (keep : α → Bool) (a t v : Tape) (xs : List α)
    (s3 : Tape) :
    ∃ n : ℕ, n ≤ 5 * (xs.length + (xs.map (fun x => (key x).length)).sum) + 1 ∧
      drive sift n (SiftPC.scan, unary xs.length ++ false :: a, protect (xs.map keep) t, s3,
        siftWords key xs v) =
        some (SiftPC.emit, a, t, siftPile key (xs.filter keep) s3, false :: v) := by
  induction xs generalizing s3 with
  | nil => exact ⟨1,by simp,rfl⟩
  | cons x xs ih =>
    let u := unary xs.length ++ false::a
    let m := protect (xs.map keep) t
    let r := siftWords key xs v
    cases hk : keep x with
    | true =>
      obtain ⟨n,hn,h⟩ := ih (true :: protect (key x) s3)
      have g := sift_take (key x) u m s3 r
      simp only [List.filter_cons,hk,if_true,List.map_cons,List.sum_cons,List.length_cons]
      refine ⟨3*(key x).length+1+n+2,by omega,?_⟩
      exact (drive_join _ g _).trans h
    | false =>
      obtain ⟨n,hn,h⟩ := ih s3
      have g := sift_drop (key x).reverse u m s3 r
      rw [List.length_reverse] at g
      simp only [List.filter_cons,hk,Bool.false_eq_true,if_false,List.map_cons,List.sum_cons,List.length_cons]
      refine ⟨2*(key x).length+1+n+2,by omega,?_⟩
      exact (drive_join _ g _).trans h

#print axioms sift_fwd
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
