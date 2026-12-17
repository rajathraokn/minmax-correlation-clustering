import CorrelationClustering.AstraDeviceChildMaskList

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def emptyJobs (ps : List (Finset (Fin n))) (f : Finset (Fin n) → Retained n) :=
  ∀ P ∈ ps, (f P).1.val.rows = []

theorem child_mask_input (ps : List (Finset (Fin n))) (f : Finset (Fin n) → Retained n)
    (h : emptyJobs ps f) :
    childBlocks (ps.map fun P => (P,f P)) = emptyBlocks ps := by
  rw [childBlocks,List.map_map,emptyBlocks]
  apply List.map_congr_left
  intro P hp
  simp only [Function.comp_apply,h P hp,List.map_nil]

#print axioms child_mask_input
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def maskRemainder (U : Finset (Fin n)) (w : Tape) := false::protect (packedMask U) w

theorem child_mask_record (ps : List (GridPass n)) (U : Finset (Fin n))
    (jobs : List (Finset (Fin n))) (f : Finset (Fin n) → Retained n) (w : Tape)
    (h : emptyJobs jobs f) :
    recordStream ps U (jobs.map fun P => (P,f P)) w =
      blocksFeed (passBlocks ps) [false] ++ blocksFeed (emptyBlocks jobs) (maskRemainder U w) := by
  rw [recordStream,child_mask_input jobs f h,← child_feed_append]
  rfl

#print axioms child_mask_record
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def maskStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n)) (U : Finset (Fin n))
    (jobs : List (Finset (Fin n))) (w : Tape) :=
  (unary n,maskJobs jobs.reverse (protect (maskRemainder U w) (scaleTape Z)),wordBits (n := n) none,
    protect (blocksFeed (passBlocks ps) [false]).reverse (matrixInput read))

theorem child_mask_start (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (jobs : List (Finset (Fin n))) (f : Finset (Fin n) → Retained n)
    (w : Tape) (h : emptyJobs jobs f) :
    let tab := jobs.map fun P => (P,f P)
    Stops childMasks (.next,maskStart read Z ps U jobs w)
      (.done,unary n,scaleTape Z,wordBits (n := n) none,
        protect (recordStream ps U tab w).reverse (matrixInput read))
      (maskJobTime n jobs.length (maskRemainder U w)) := by
  intro tab
  unfold tab
  rw [child_mask_record ps U jobs f w h]
  exact child_mask_run jobs _ _ _ _ _ _

#print axioms child_mask_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
