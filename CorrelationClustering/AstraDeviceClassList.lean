import CorrelationClustering.AstraDeviceClassTasks

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def classGather := gather classCell classEntry

theorem class_prepend (U : Finset (Fin n)) (d : ClassTask n) (i : ℕ) (h : classTrace U d i)
    (a t z v : Tape) :
    drive classGather (classFee U d i) (.inr .next,gatherArgs (classArgs U d) true a t z v) =
      some (.inr .next,a,true::protect (packedMask (classValue U d)) t,z,v) := by
  have g := gather_call classCell classEntry h true a t z v
  simp only [if_true,List.append_nil,classFee,protect,List.append_assoc,List.nil_append] at g ⊢
  exact g

#print axioms class_prepend
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Feed the calls in reverse order so their answers are prepended in
source order. Preserve a separate caller suffix on every stack. -/
def classFeed (U : Finset (Fin n)) (ds : List (ClassTask n)) (a t z v : Tape) : Four Tape :=
  let w := gatherFeed (classArgs U) (fun _ => true) ds a z v
  (w.1,false::t,w.2.2.1,w.2.2.2)

theorem class_list (U : Finset (Fin n)) (ds : List (ClassTask n)) (h : classReady U ds)
    (a t z v : Tape) :
    ∃ i ≤ ds.length*(400*(n+2)^3),
      drive classGather i (.inr .next,classFeed U ds a t z v) =
        some (.inr .next,a,maskJobs (ds.map (classValue U)) t,z,v) := by
  induction ds generalizing a z v with
  | nil => exact ⟨0,Nat.zero_le _,rfl⟩
  | cons d ds ih =>
    let w := gatherArgs (classArgs U d) true a [false] z v
    obtain ⟨i,hi,g⟩ := ih (fun c m => h c (List.mem_cons_of_mem _ m)) w.1 w.2.2.1 w.2.2.2
    obtain ⟨j,r,hj⟩ := h d List.mem_cons_self
    have last := class_prepend U d j r a (maskJobs (ds.map (classValue U)) t) z v
    rw [List.length_cons,Nat.succ_mul ds.length]
    exact ⟨_,Nat.add_le_add hi hj,(drive_join _ g _).trans last⟩

#print axioms class_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
