import CorrelationClustering.AstraDeviceRead
import CorrelationClustering.AstraDeviceScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem read_default (x z t v : Tape) (len : z.length = x.length) :
    Stops readRow (.find,x,false::(z ++ t),[],v)
      (.done,z.reverse,v.reverse ++ (false::(z ++ t)),[],[])
      (2*x.length+3+((z.reverse ++ (false::v)).length+1)) := by
  have a : drive readRow (2*x.length+3) (.find,x,false::(z ++ t),[],v) =
      some (.back,z.reverse,t,[],z.reverse ++ (false::v)) := by
    rw [show 2*x.length+3 = (x.length+1)+(x.reverse.length+1)+1 by simp; omega,drive]
    change drive readRow (x.length+1+(x.reverse.length+1)) (.blank,x,z ++ t,[],false::v) = _
    have h := read_blank x (z ++ t) [] (false::v)
    rw [List.append_nil] at h
    rw [drive_join readRow h,read_take _ _ _ _ _ _ (by simpa using len)]
    simp
  have g := stops_after a (read_back z.reverse t (z.reverse ++ (false::v)))
  simpa using g

#print axioms read_default
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem read_one (x y z t v : Tape) (hy : y.length = x.length) (hz : z.length = x.length) :
    let back := z.reverse ++ (y.reverse ++ (true::v))
    drive readRow (2*x.length+3) (.find,x,true::(y ++ (z ++ t)),[],v) =
      some (if y = x then (ReadPhase.back,z.reverse,t,[],back) else (.find,x,t,[],back)) := by
  rw [show 2*x.length+3 = (x.length+1)+(x.reverse.length+1)+1 by simp; omega,drive]
  change drive readRow (x.length+1+(x.reverse.length+1))
    (.test true,x,y ++ (z ++ t),[],true::v) = _
  have h := read_test true x y (z ++ t) [] (true::v) hy
  rw [List.append_nil] at h
  rw [drive_join readRow h,read_take _ _ _ _ _ _ (by simpa using hz)]
  by_cases e : y = x
  · simp [e]
  · simp [e,Ne.symm e]

#print axioms read_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
