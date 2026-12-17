import CorrelationClustering.AstraDeviceLightScale
import CorrelationClustering.AstraDeviceFillScales

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def startStream : Table Bool
  | false,_ => some (true,.stay,.stay,.stay,.push false)
  | true,_ => none

def storeScale := seqTable startStream (shareTop false) (fun _ => .start)

theorem store_scale (x a t z v : Tape) :
    Stops storeScale (.inl false,a,protect x t,z,v)
      (.inr .done,a,protect x t,z,protect x.reverse (false::v)) (1+1+(6*x.length+3)) := by
  have h : Stops startStream (false,a,protect x t,z,v) (true,a,protect x t,z,false::v) 1 :=
    ⟨rfl,rfl⟩
  exact seq_stops (q := shareTop false) (fun _ => .start) h (share_top false x t a z (false::v))

theorem light_widths (n Z : ℕ) :
    (scaleTape Z).length ≤ 2*Z+1 ∧
    (scaleTape (lightZ (rounds n) Z)).length ≤ 2*(rounds n*Z+19)+1 := by
  let y := scaleTape Z
  let w := scaleTape (lightZ (rounds n) Z)
  have size : y.length ≤ 2*Z+1 := by
    unfold y scaleTape
    rw [protect_length,field_length,List.length_nil]
    have : Z.size ≤ Z := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have narrow : w.length ≤ 2*(rounds n*Z+19)+1 := by
    have cap : (lightZ (rounds n) Z).size ≤ rounds n*Z+19 := by
      rw [Nat.size_le,lightZ,mul_assoc,pow_add,mul_comm (2^(rounds n*Z))]
      exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide : 0 < 524288)
    unfold w scaleTape
    rw [protect_length,field_length,List.length_nil]
    omega
  exact ⟨size,narrow⟩

def launchStream := seqTable (seqTable storeScale (patchPair lightScale lightEntry)
  (fun _ => .inl false)) streamLight (fun _ => .inl .start)

theorem launch_stream (hn : 0 < n) (ds : List (Finset (Fin n))) (Z : ℕ) (t z v : Tape) :
    let y := scaleTape Z
    let w := scaleTape (lightZ (rounds n) Z)
    let a := protect (unary n) []
    let s := protect y (maskStream ds.reverse t)
    let feed := scaleStream ds w []
    ∃ i ≤ 1000*(n+rounds n*Z+1)+3*feed.length, Stops launchStream
      (.inl (.inl (.inl false)),a,s,z,v)
      (.inr (.inr (.inr true)),protect w.reverse a,t,z,scaleStream ds w (protect y.reverse (false::v))) i := by
  intro y w a s feed
  have h := store_scale y a (maskStream ds.reverse t) z v
  obtain ⟨j,hj,g⟩ := light_scale hn Z
  have pre := seq_stops (q := patchPair lightScale lightEntry) (fun _ => .inl false) h
    (patch_pair g [] (maskStream ds.reverse t) z (protect y.reverse (false::v)))
  have run := seq_stops (q := streamLight) (fun _ => .inl .start) pre
    (stream_light ds w a t z (protect y.reverse (false::v)))
  have le : Z ≤ rounds n*Z := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have size : y.length ≤ 2*Z+1 := (light_widths n Z).1
  have narrow : w.length ≤ 2*(rounds n*Z+19)+1 := (light_widths n Z).2
  refine ⟨_,?_,run⟩
  unfold feed
  rw [scale_stream_size]
  have bound : (6*w.length+5*n+9)*ds.length ≤ 3*((2*w.length+4*n+4)*ds.length) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

#print axioms store_scale
#print axioms light_widths
#print axioms launch_stream
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
