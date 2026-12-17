import CorrelationClustering.AstraDeviceTouchBuild

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def touchIndex (hit : Finset (Fin n)) (f : Fin n → Fin n) (xs : List (Fin n)) :=
  protect (framed id ((enumerate xs hit).map (touchWord f))) []

theorem touch_index (hit : Finset (Fin n)) (f : Fin n → Fin n) (x : Fin n) (xs : List (Fin n)) :
    touchIndex hit f (x::xs) =
      if maskBit hit x then true::true::pushChunk (wordBits (some (f x))) (touchIndex hit f xs)
      else touchIndex hit f xs := by
  simp only [maskBit_iff]
  by_cases e : x ∈ hit
  · simp [touchIndex,enumerate,e,framed,tagged_protect,tagged,pushChunk,touchWord]
  · simp [touchIndex,enumerate,e]

#print axioms touch_index
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem touch_fill (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (xs ys : List (Fin n)) (v : Tape) :
    let rem := xs.reverse ++ ys
    Stops buildTouch (.next,touchQueries U f ys,touchIndex hit f ys,
      bitPairs (maskBit hit) (maskBit U) xs,idStream (xs.map f) v)
      (.done,touchQueries U f rem,touchIndex hit f rem,[],v)
      (xs.length*(3*labelWidth n+5)+1) := by
  induction xs generalizing ys with
  | nil => rw [List.length_nil,zero_mul]; exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    let x := wordBits (some (f i))
    have step := touch_copy (maskBit hit i) (maskBit U i) x (false::touchQueries U f ys)
      (touchIndex hit f ys) (bitPairs (maskBit hit) (maskBit U) xs) (idStream (xs.map f) v)
    rw [show x.length = labelWidth n from field_length _ _,← touch_index] at step
    have e : true::maskBit U i::pushChunk x (false::touchQueries U f ys) =
        touchQueries U f (i::ys) := by
      rw [touchQueries,tagged_protect]
      rfl
    rw [e] at step
    dsimp only
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.succ_mul,
      show xs.length*(3*labelWidth n+5)+(3*labelWidth n+5)+1 =
        3*labelWidth n+2+(xs.length*(3*labelWidth n+5)+1)+3 by omega]
    exact ⟨(stops_after step (ih (i::ys))).1,rfl⟩

#print axioms touch_fill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def touchBuildTime (n : ℕ) (v : Tape) :=
  v.length+1+(4*n+3+(n*(3*labelWidth n+5)+1))

theorem touch_build (U hit : Finset (Fin n)) (f : Fin n → Fin n) (v : Tape) :
    let xs := List.finRange n
    let buf := v.reverse ++ (writtenIds (xs.map f) []).reverse
    Stops buildTouch (.start,[],bitPairs (maskBit U) (maskBit hit) xs,buf,[])
      (.done,touchQueries U f xs,protect (touchTable hit f) [],[],v) (touchBuildTime n buf) := by
  intro xs buf
  have a := touch_move (bitPairs (maskBit U) (maskBit hit) xs) buf []
  have e : buf.reverse ++ [] = writtenIds (xs.map f) v := by
    simp only [buf,List.reverse_append,List.reverse_reverse,List.append_nil,leaf_write]
  rw [e] at a
  have b := touch_mask (maskBit U) (maskBit hit) xs [] (writtenIds (xs.map f) v)
  have c := touch_fill U hit f xs.reverse [] v
  have l : xs.length = n := List.length_finRange
  rw [l,List.append_nil] at b
  dsimp only at c
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,l,List.map_reverse,reclaim_written] at c
  exact stops_after a (stops_after b c)

#print axioms touch_build
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
