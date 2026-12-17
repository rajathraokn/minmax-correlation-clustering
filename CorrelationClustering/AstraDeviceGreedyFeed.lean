import CorrelationClustering.AstraDeviceGreedyRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive FeedPC where
  | start | read | first | second | tag | back | put | more | flag | done
  deriving Fintype

/-- Count vertices by walking the saved split flags and put the heavy
mask in reverse order. Restore the flags over their untouched suffix. -/
def greedyFeed : Table FeedPC
  | .start, _ => some (.read,.push false,.push false,.stay,.stay)
  | .read, (_,_,some true,some b) => some (.first,.push b,.stay,.pop,.pop)
  | .first, (_,_,some d,_) => some (.second,.push true,.push d,.pop,.stay)
  | .second, (_,_,some d,_) => some (.tag,.stay,.push d,.pop,.stay)
  | .tag, _ => some (.read,.stay,.push true,.stay,.stay)
  | .read, _ => some (.back,.stay,.stay,.stay,.stay)
  | .back, (_,some true,_,_) => some (.put,.stay,.pop,.stay,.stay)
  | .put, (_,some d,_,_) => some (.more,.stay,.pop,.push d,.stay)
  | .more, (_,some d,_,_) => some (.flag,.stay,.pop,.push d,.stay)
  | .flag, _ => some (.back,.stay,.stay,.push true,.stay)
  | .back, _ => some (.done,.stay,.pop,.stay,.stay)
  | _, _ => none

variable {α : Type}

theorem greedy_feed_list (f g h : α → Bool) (cs : List α) (a t z v : Tape) :
    let w := framed (fun c => [f c,g c]) cs ++ z
    drive greedyFeed (8*cs.length+1) (.read,a,t,w,cs.map h ++ v) =
      some (.back,passBits (cs.map h) a,t,w,v) := by
  intro w
  unfold w
  induction cs generalizing a t with
  | nil => rfl
  | cons c cs ih =>
    let y := framed (fun d => [f d,g d]) cs ++ z
    have start : drive greedyFeed 4 (.read,a,t,true::f c::g c::y,h c::(cs.map h ++ v)) =
        some (.read,true::h c::a,true::g c::f c::t,y,cs.map h ++ v) := rfl
    have r := ih (true::h c::a) (true::g c::f c::t)
    rw [List.length_cons,show 8*(cs.length+1)+1 = 4+((8*cs.length+1)+4) by omega]
    change drive greedyFeed _ (.read,a,t,true::f c::g c::y,h c::(cs.map h ++ v)) = _
    rw [drive_join _ start,drive_join _ r]
    rfl

#print axioms greedy_feed_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem greedy_feed (U H : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (t z v : Tape) :
    let w := splitFlags U f b ++ z
    Stops greedyFeed (.start,[],t,w,packedMask H ++ v)
      (.done,protect (packedMask H).reverse [],t,w,v) (8*n+3) := by
  intro w
  have g := greedy_feed_list (fun c => decide (f c = b)) (maskBit U) (maskBit H)
    (List.finRange n) (false::[]) (false::t) z v
  dsimp only at g
  rw [List.length_finRange,pass_bits] at g
  have h : drive greedyFeed 1 (.start,[],t,w,packedMask H ++ v) =
      some (.read,[false],false::t,w,packedMask H ++ v) := rfl
  rw [show 8*n+3 = 1+((8*n+1)+1) by omega]
  exact stops_after h (stops_after g ⟨rfl,rfl⟩)

#print axioms greedy_feed
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (H : Finset (Fin n))

def runPack := seqTable greedyFeed greedyTable (fun _ => GreedyPC.start)

theorem greedy_pack (U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (t z v : Tape) :
    let w := splitFlags U f b ++ z
    let cs := List.finRange n
    Stops runPack (.inl .start,[],t,w,packedMask H ++ (triangleTape get u cs ++ v))
      (.inr .done,[],protect (packedMask (greedySet get u H cs)) t,protect (packedMask H) w,v)
      (8*n+3+1+greedyTime n) := by
  intro w cs
  exact seq_stops (q := greedyTable) (fun _ => GreedyPC.start)
    (greedy_feed U H f b t z _) (greedy_run get u H t w v)

#print axioms greedy_pack
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
