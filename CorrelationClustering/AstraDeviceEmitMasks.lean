import CorrelationClustering.AstraDeviceScanRings

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- Claude Code Opus 5.5 proposed delaying each marker until the next read.
   The synchronized transfer then consumes exactly one step per frame bit. -/
inductive EmitPC where
  | emit (b : Bool) | copy | done
  deriving Fintype

def emitFrames : Table EmitPC
  | .emit b,(_,_,some true,some true) => some (.copy,.push b,.push b,.pop,.pop)
  | .emit b,(_,_,some false,some false) => some (.done,.push b,.push b,.pop,.pop)
  | .copy,(_,_,some i,some j) => some (.emit true,.push i,.push j,.pop,.pop)
  | _,_ => none

def emitPile : Tape → Tape → Tape
  | [],a => a
  | b::xs,a => emitPile xs (true::b::a)

theorem emit_pile (x y a : Tape) :
    emitPile x (protect y a) = protect (x.reverse ++ y) a := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::y)

theorem emit_loop (x y : Tape) (len : x.length = y.length) (b : Bool) (a t z v : Tape) :
    drive emitFrames (2*x.length+1) (.emit b,a,t,protect x z,protect y v) =
      some (.done,emitPile x (b::a),emitPile y (b::t),z,v) := by
  induction x generalizing y b a t with
  | nil =>
    cases y with
    | nil => rfl
    | cons => simp at len
  | cons i x ih =>
    cases y with
    | nil => simp at len
    | cons j y =>
      rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
      exact ih y (by simpa using len) true (i::b::a) (j::b::t)

theorem emit_frames (x y : Tape) (len : x.length = y.length) (a t z v : Tape) :
    Stops emitFrames (.emit false,a,t,protect x z,protect y v)
      (.done,protect x.reverse a,protect y.reverse t,z,v) (2*x.length+1) := by
  have h := emit_loop x y len false a t z v
  have aux (w u : Tape) : emitPile w (false::u) = protect w.reverse u := by
    simpa only [List.append_nil] using emit_pile w [] u
  rw [aux,aux] at h
  exact ⟨h,rfl⟩

def emitMasks := seqTable scanRings emitFrames (fun _ => .emit false)

theorem emit_masks (rs : List RingRow) (t z v : Tape) :
    Stops emitMasks (.inl .start,ringInput rs t z v)
      (.inr .done,protect (rs.map Prod.fst) [],protect (rs.map ringFlag) t,z,v)
      (6*rs.length+3*ringCount rs+4) := by
  have g := scan_rings rs [] t z v
  have h := emit_frames (rs.map Prod.fst).reverse (rs.map ringFlag).reverse (by simp) [] t z v
  rw [List.reverse_reverse,List.reverse_reverse,List.length_reverse,List.length_map] at h
  rw [show 6*rs.length+3*ringCount rs+4 =
    4*rs.length+3*ringCount rs+2+1+(2*rs.length+1) by omega]
  exact seq_stops (q := emitFrames) (fun _ => .emit false) g h

#print axioms emit_pile
#print axioms emit_loop
#print axioms emit_frames
#print axioms emit_masks
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
