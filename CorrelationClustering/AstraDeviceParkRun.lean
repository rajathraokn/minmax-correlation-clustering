import CorrelationClustering.AstraDeviceParkSize

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def decisionLog (H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z : Tape) :=
  protect (packedMask H) (splitFlags U f b ++ heavyWidth n z)

theorem park_log (H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z t : Tape) :
    pushChunk (decisionLog H U f b z) t =
      pushChunk z (pushChunk (widthTag (labelWidth n))
        (pushChunk (splitFlags U f b) (pushChunk (protect (packedMask H) []) t))) := by
  have e : decisionLog H U f b z = protect (packedMask H) [] ++
      (splitFlags U f b ++ (widthTag (labelWidth n) ++ z)) := by
    simp [decisionLog,protect,widthTag,heavyWidth]
  rw [e,push_chunk,push_chunk,push_chunk]

#print axioms park_log
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def parkTime (n : ℕ) (z : Tape) := 13*n+5*labelWidth n+2*z.length+11

def parkedGrid (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z : Tape) :=
  parked (packedMask Q).reverse (gridTape f) (decisionLog H U f b z)

theorem park_run (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z : Tape) :
    Stops parkLeaf (.start,decisionOut Q H U f b z [])
      (.done,unary n,parkedGrid Q H U f b z,wordBits (n := n) none,[]) (parkTime n z) := by
  let a := (packedMask Q).reverse
  let t := false::gridTape f
  let w := labelWidth n
  let x := pushChunk (protect (packedMask H) []) t
  let y := pushChunk (splitFlags U f b) x
  have len : a.length = n := by simp [a,packedMask]
  have p := park_mask (packedMask H) a t (splitFlags U f b ++ heavyWidth n z) []
  rw [show (packedMask H).length = n by simp [packedMask]] at p
  have q := park_flags (List.finRange n) (fun c => decide (f c = b)) (maskBit U)
    a x (heavyWidth n z) []
  dsimp only at q
  rw [List.length_finRange] at q
  have r := park_width w a y z []
  rw [List.append_nil,show widthTag w ++ z = heavyWidth n z by
    simp [widthTag,heavyWidth,w]] at r
  have s := park_rest a (pushChunk (widthTag w) y) z (blanks w)
  have last := park_end a (gridTape f) (decisionLog H U f b z) len
  rw [park_log] at last
  rw [show parkTime n z = 4*n+2+(6*n+2+(4*w+2+(2*z.length+1+
    (w+1+(2*n+1+(n+1))))))+1 by unfold parkTime w; omega]
  exact ⟨(stops_after p (stops_after q (stops_after r (stops_after s last)))).1,rfl⟩

#print axioms park_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
