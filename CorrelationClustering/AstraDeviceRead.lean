import CorrelationClustering.AstraDeviceCompare

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ReadPhase where
  | find
  | test (same : Bool)
  | blank
  | take (hit : Bool)
  | back
  | done
  deriving Fintype, DecidableEq

/-- A row has a marker, key and value. The final false marker precedes
one default value. On a hit or default, replace the key by the reversed
value. On a miss, restore the key while skipping the value. -/
def readRow : Table ReadPhase
  | .find, (_,some true,_,_) => some (.test true,.stay,.pop,.stay,.push true)
  | .find, (_,some false,_,_) => some (.blank,.stay,.pop,.stay,.push false)
  | .test b, (some x,some y,_,_) =>
      some (.test (b && (x == y)),.pop,.pop,.push x,.push y)
  | .test b, (none,_,_,_) => some (.take b,.stay,.stay,.stay,.stay)
  | .blank, (some x,_,_,_) => some (.blank,.pop,.stay,.push x,.stay)
  | .blank, (none,_,_,_) => some (.take true,.stay,.stay,.stay,.stay)
  | .take b, (_,some y,some x,_) =>
      some (.take b,.push (if b then y else x),.pop,.pop,.push y)
  | .take b, (_,_,none,_) => some (if b then .back else .find,.stay,.stay,.stay,.stay)
  | .back, (_,_,_,some y) => some (.back,.stay,.push y,.stay,.pop)
  | .back, (_,_,_,none) => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem read_back (x y v : Tape) :
    Stops readRow (.back,x,y,[],v) (.done,x,v.reverse ++ y,[],[]) (v.length+1) := by
  refine ⟨?_,rfl⟩
  induction v generalizing y with
  | nil => rfl
  | cons a v ih =>
    rw [List.length_cons,drive]
    change drive readRow (v.length+1) (.back,x,a::y,[],v) = _
    rw [ih]
    simp

#print axioms read_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem read_blank (x y u v : Tape) :
    drive readRow (x.length+1) (.blank,x,y,u,v) =
      some (.take true,[],y,x.reverse ++ u,v) := by
  induction x generalizing u with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons,drive]
    change drive readRow (x.length+1) (.blank,x,y,a::u,v) = _
    rw [ih]
    simp

#print axioms read_blank
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem read_test (b : Bool) (x y t u v : Tape) (len : y.length = x.length) :
    drive readRow (x.length+1) (.test b,x,y ++ t,u,v) =
      some (.take (b && decide (x = y)),[],t,x.reverse ++ u,y.reverse ++ v) := by
  induction x generalizing b y u v with
  | nil =>
    have : y = [] := by simpa using len
    subst y
    cases b <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => simp at len
    | cons d ys =>
      rw [List.length_cons,drive]
      change drive readRow (xs.length+1)
        (.test (b && (a == d)),xs,ys ++ t,a::u,d::v) = _
      rw [ih _ _ _ _ (by simpa using len),compare_tail]
      simp

#print axioms read_test
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem read_take (b : Bool) (x y t u v : Tape) (len : y.length = u.length) :
    drive readRow (u.length+1) (.take b,x,y ++ t,u,v) =
      some ((if b then ReadPhase.back else ReadPhase.find),
        (if b then y else u).reverse ++ x,t,[],y.reverse ++ v) := by
  induction u generalizing x y v with
  | nil =>
    have : y = [] := by simpa using len
    subst y
    cases t <;> cases b <;> rfl
  | cons a u ih =>
    cases y with
    | nil => simp at len
    | cons d ys =>
      rw [List.length_cons,drive]
      change drive readRow (u.length+1)
        (.take b,(if b then d else a)::x,ys ++ t,u,d::v) = _
      rw [ih _ _ _ (by simpa using len)]
      cases b <;> simp

#print axioms read_take
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
