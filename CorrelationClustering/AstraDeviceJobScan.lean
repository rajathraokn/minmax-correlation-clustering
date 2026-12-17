import CorrelationClustering.AstraDeviceJobCompare

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem job_park (h : Bool) (P Q : Finset (Fin n)) (a t z v : Tape) :
    drive jobMachine (6*n+3) (.scan h,true::protect (packedMask Q) a,protect (packedMask P) t,z,v) =
      some (.scan (h || decide (Q = P)),a,protect (packedMask P) t,z,
        true::protect (packedMask Q).reverse v) := by
  let x := packedMask Q
  let y := packedMask P
  have lx : x.length = n := by simp [x,packedMask]
  have ly : y.length = n := by simp [y,packedMask]
  have eq : x = y ↔ Q = P := packedMask_eq Q P
  have r := job_compare h true x y a t (false::z) (false::v) (lx.trans ly.symm)
  simp only [lx,eq,Bool.true_and,pushChunk,← tagged_protect] at r
  have w := job_rewind (h || decide (Q = P)) y.reverse a (false::t) z
    (true::protect x.reverse v)
  rw [List.length_reverse,ly,pushChunk,List.reverse_reverse,← tagged_protect] at w
  rw [show 6*n+3 = (3*n+1+(3*n+1))+1 by omega]
  exact (drive_join _ r _).trans w

#print axioms job_park
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem job_unpark (h : Bool) (Q : Finset (Fin n)) (a t z v : Tape) :
    drive jobMachine (3*n+2) (.back h,a,t,z,true::protect (packedMask Q).reverse v) =
      some (.back h,true::protect (packedMask Q) a,t,z,v) := by
  have r := job_restore h (packedMask Q).reverse (false::a) t z v
  rw [List.length_reverse,show (packedMask Q).length = n by simp [packedMask],
    pushChunk,List.reverse_reverse,← tagged_protect] at r
  cases h <;> exact r

#print axioms job_unpark
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Scan the complete suffix and restore both the suffix and the query. -/
theorem job_scan (h : Bool) (P : Finset (Fin n)) (ps : List (Finset (Fin n))) (a t z v : Tape) :
    drive jobMachine (ps.length*(9*n+5)+1) (.scan h,maskJobs ps a,protect (packedMask P) t,z,v) =
      some (.back (h || decide (P ∈ ps)),maskJobs ps a,protect (packedMask P) t,z,v) := by
  induction ps generalizing h v with
  | nil => simp only [List.length_nil,zero_mul,List.not_mem_nil,decide_false,Bool.or_false]; rfl
  | cons Q ps ih =>
    let b := h || decide (Q = P)
    let w := true::protect (packedMask Q).reverse v
    have e : (h || decide (P ∈ Q::ps)) = (b || decide (P ∈ ps)) := by
      simp [b,Bool.or_assoc,eq_comm]
    have r := job_park h P Q (maskJobs ps a) t z v
    rw [e,maskJobs,List.length_cons,Nat.succ_mul,
      show ps.length*(9*n+5)+(9*n+5)+1 =
        6*n+3+(ps.length*(9*n+5)+1+(3*n+2)) by omega,
      drive_join _ r,drive_join _ (ih b w)]
    exact job_unpark _ Q _ _ _ _

#print axioms job_scan
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
