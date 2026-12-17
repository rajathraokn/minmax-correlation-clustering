import CorrelationClustering.AstraDeviceShareSupply

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive StitchPC where
  | start | seal | scan | read | low | bit | high | done
  deriving Fintype

def stitch : Table StitchPC
  | .start,_ => some (.seal,.stay,.stay,.stay,.push false)
  | .seal,_ => some (.scan,.stay,.stay,.stay,.push true)
  | .scan,(_,some true,_,_) => some (.read,.stay,.pop,.stay,.stay)
  | .read,(_,some b,_,_) => some (.low,.stay,.pop,.stay,.push b)
  | .low,_ => some (.bit,.stay,.stay,.stay,.push true)
  | .bit,_ => some (.high,.stay,.stay,.stay,.push true)
  | .high,_ => some (.scan,.stay,.stay,.stay,.push true)
  | .scan,(_,some false,_,_) => some (.done,.stay,.pop,.stay,.push true)
  | _,_ => none

theorem stitch_scan (x y a t z v w : Tape) :
    drive stitch (5*x.length+1) (.scan,a,protect x t,z,protect (protect y w) v) =
      some (.done,a,t,z,true::protect (protect (x.reverse++y) w) v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 5*(x.length+1)+1 = 5*x.length+1+1+1+1+1+1 by omega]
    exact ih (b::y)

def oneScale := seqTable (shareTop true) stitch (fun _ => .start)

theorem one_scale (x w a t z v : Tape) (live : v.head?.isSome = true) :
    Stops oneScale (.inl .start,protect w.reverse a,protect x.reverse t,z,v)
      (.inr .done,protect w.reverse a,t,z,true::protect (protect x w) v)
      (6*w.length+5*x.length+7) := by
  have h := share_top true w.reverse a (protect x.reverse t) z v
  simp only [sourceState,if_true,List.length_reverse,extendJob,conditionalFrame,live,
    List.reverse_reverse] at h
  have g := stitch_scan x.reverse [] (protect w.reverse a) t z v w
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  have s : Stops stitch (.start,protect w.reverse a,protect x.reverse t,z,protect w v)
      (.done,protect w.reverse a,t,z,true::protect (protect x w) v) (5*x.length+1+1+1) :=
    ⟨g,rfl⟩
  rw [show 6*w.length+5*x.length+7 = 6*w.length+3+1+(5*x.length+1+1+1) by omega]
  exact seq_stops (q := stitch) (fun _ => .start) h s

def fillScales := series oneScale (.inl .start)

def maskStream (ds : List (Finset (Fin n))) (t : Tape) :=
  seriesFeed (fun U => protect (packedMask U).reverse) ds t

def scaleStream (ds : List (Finset (Fin n))) (w v : Tape) :=
  seriesFeed (fun U => protect (protect (packedMask U) w)) ds v

theorem fill_scales (ds acc : List (Finset (Fin n))) (w a t z v : Tape) :
    Stops fillScales (.inr false,protect w.reverse a,maskStream ds t,z,scaleStream acc w v)
      (.inr true,protect w.reverse a,t,z,scaleStream (ds.reverse++acc) w v)
      ((6*w.length+5*n+9)*ds.length+1) := by
  induction ds generalizing acc with
  | nil => simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero]; exact ⟨rfl,rfl⟩
  | cons U ds ih =>
    have live : (scaleStream acc w v).head?.isSome = true := by cases acc <;> rfl
    have h := one_scale (packedMask U) w a (maskStream ds t) z (scaleStream acc w v) live
    rw [show (packedMask U).length = n by simp [packedMask]] at h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show (6*w.length+5*n+9)*ds.length+(6*w.length+5*n+9)+1 =
        6*w.length+5*n+7+2+((6*w.length+5*n+9)*ds.length+1) by omega]
    exact stops_after (series_one h) (ih (U::acc))

inductive PrimePC where
  | start | scan | bit | tag | done
  deriving Fintype

def primeScale : Table PrimePC
  | .start,_ => some (.scan,.push false,.stay,.stay,.push false)
  | .scan,(_,some true,_,_) => some (.bit,.stay,.pop,.stay,.stay)
  | .bit,(_,some b,_,_) => some (.tag,.push b,.pop,.stay,.stay)
  | .tag,_ => some (.scan,.push true,.stay,.stay,.stay)
  | .scan,(_,some false,_,_) => some (.done,.stay,.pop,.stay,.stay)
  | _,_ => none

theorem prime_scan (x y a t z v : Tape) :
    drive primeScale (3*x.length+1) (.scan,protect y a,protect x t,z,v) =
      some (.done,protect (x.reverse++y) a,t,z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih (b::y)

def streamLight := seqTable primeScale fillScales (fun _ => .inr false)

theorem stream_light (ds : List (Finset (Fin n))) (w a t z v : Tape) :
    Stops streamLight (.inl .start,a,protect w (maskStream ds.reverse t),z,v)
      (.inr (.inr true),protect w.reverse a,t,z,scaleStream ds w v)
      (3*w.length+2+1+((6*w.length+5*n+9)*ds.length+1)) := by
  have h := prime_scan w [] a (maskStream ds.reverse t) z (false::v)
  rw [List.append_nil] at h
  have p : Stops primeScale (.start,a,protect w (maskStream ds.reverse t),z,v)
      (.done,protect w.reverse a,maskStream ds.reverse t,z,false::v) (3*w.length+2) :=
    ⟨h,rfl⟩
  have g := fill_scales ds.reverse [] w a t z v
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  exact seq_stops (q := fillScales) (fun _ => .inr false) p g

theorem scale_stream_size (ds : List (Finset (Fin n))) (w : Tape) :
    (scaleStream ds w []).length = (2*w.length+4*n+4)*ds.length+1 := by
  induction ds with
  | nil => simp [scaleStream,seriesFeed]
  | cons U ds ih =>
    change (true::protect (protect (packedMask U) w) (scaleStream ds w [])).length = _
    rw [List.length_cons,protect_length,protect_length,ih,List.length_cons,Nat.mul_succ,
      show (packedMask U).length = n by simp [packedMask]]
    omega

#print axioms stitch_scan
#print axioms one_scale
#print axioms fill_scales
#print axioms prime_scan
#print axioms stream_light
#print axioms scale_stream_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
