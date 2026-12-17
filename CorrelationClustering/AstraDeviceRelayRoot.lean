import CorrelationClustering.AstraDeviceExactRoot
import CorrelationClustering.AstraBoxFrontGraph

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History UnitBox
variable {n : ℕ}

def relaySuffix (n : ℕ) := (UnitBox.wirePair (clockBase n) []).reverse

theorem relay_suffix (n : ℕ) (u : Tape) :
    (UnitBox.wireSplit (u ++ relaySuffix n).reverse).1 = clockBase n := by
  rw [relaySuffix,List.reverse_append,List.reverse_reverse]
  have h (x y : Tape) : UnitBox.wirePair x [] ++ y = UnitBox.wirePair x y := by
    simp [UnitBox.wirePair]
  rw [h,UnitBox.wire_split]

def relayTape (out : Tape) := UnitBox.wirePair (UnitBox.wireSplit out.reverse).1
  (UnitBox.wirePair (UnitBox.wireSplit out).1 [])

theorem relay_unpack (n : ℕ) (word rest : Tape) :
    relayTape (UnitBox.wirePair word (rest ++ relaySuffix n)) =
      handoffInput n (UnitBox.wirePair word []) := by
  have eq : UnitBox.wirePair word (rest ++ relaySuffix n) =
      UnitBox.wirePair word rest ++ relaySuffix n := by simp [UnitBox.wirePair]
  rw [relayTape,UnitBox.wire_split,eq,relay_suffix]
  rfl

theorem relay_strip (ks : List KeyInput) (t w : Tape) (h : WireResult ks t w) :
    WireResult ks [] (UnitBox.wirePair (UnitBox.wireSplit w).1 []) := by
  unfold WireResult at *
  cases e : selectJob (numberJobs ks) with
  | none =>
    rw [e] at h
    change w = UnitBox.wirePair [] t at h
    rw [h,UnitBox.wire_split]
  | some a =>
    rw [e] at h
    obtain ⟨x,rfl,hx⟩ := h
    rw [UnitBox.wire_split]
    exact ⟨x,rfl,hx⟩

def relayMatrix {d : ℕ} (n : ℕ) (x : Fin d → ℚ) :=
  UnitBox.wireRow ((rootPlan n).map (slotValue x))

theorem relay_plan (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n)
    (a : Offer n r) (ha : handoffOffer G r = some a)
    (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (e : values a.read = pointTable (List.finRange n) r x) :
    (relayMatrix n x).length ≤ (binaryWork G r)^2 := by
  have base := (canopy_search (reload G r).1 r (reload_aligned G r) n le_rfl a ha).2
  have ok : Canopy r (canopyBits n r) a.read := canopy_mono base
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by unfold canopyStep; positivity)))
  have width : ∀ q ∈ (rootPlan n).map (slotValue x), digits q ≤ canopyBits n r+1 := by
    intro q h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,hy,hj⟩ := List.mem_flatMap.mp hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
    let i : Fin n := ⟨y,List.mem_range.mp hy⟩
    let k : Fin n := ⟨z,List.mem_range.mp hz⟩
    change digits (slotValue x (squareIndex n i.val k.val+2)) ≤ _
    rw [slot_shift,← offset_index r]
    change digits (pointAt x (colAddress (List.finRange n) r ([],i,k,i,k))) ≤ _
    rw [congrFun (point_address r x) ([],i,k,i,k),← e]
    exact digits_le (ok _).1
  have le : n*n ≤ Exec.cellCap n r := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 4)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  apply (dense_wire _ _ width).trans
  rw [List.length_map,root_plan]
  exact (Nat.mul_le_mul_right _ le).trans (canopy_cap G r hn)

theorem relay_root (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (out : Tape)
    (h : RootResult (graphKeys (List.finRange n) G.pos G.neg r n) (relaySuffix n) out) :
    ∃ word rest : Tape,
      WireResult (graphKeys (List.finRange n) G.pos G.neg r n) [] (UnitBox.wirePair word []) ∧
      out = UnitBox.wirePair word (rest ++ relaySuffix n) ∧
      rest.length ≤ (binaryWork G r)^2+1 := by
  obtain ⟨w,run,rfl⟩ := h
  have clean := relay_strip _ _ _ run
  rcases handoff_reply G r _ _ run with ⟨rfl,_⟩ | ⟨a,x,rfl,ha,_,e,_⟩
  · rw [UnitBox.wire_split] at clean
    exact ⟨[],[],clean,by simp [rootReturn,UnitBox.wire_split],by simp⟩
  rw [UnitBox.wire_split] at clean
  refine ⟨pointWord a.B x,relayMatrix n x ++ [false],clean,?_,?_⟩
  · have size : (graphKeys (List.finRange n) G.pos G.neg r n).length - 1 = n := by
      simp [graphKeys]
    rw [size,root_wire,List.append_assoc]
    rfl
  · rw [List.length_append]
    exact Nat.add_le_add_right (relay_plan G r hn a ha x e) 1

theorem relay_cap (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n) (out : Tape)
    (h : RootResult (graphKeys (List.finRange n) G.pos G.neg r n) (relaySuffix n) out) :
    out.length ≤ clockCap n r ∧
    ∃ w, WireResult (graphKeys (List.finRange n) G.pos G.neg r n) [] w ∧
      relayTape out = handoffInput n w := by
  obtain ⟨word,rest,run,rfl,le⟩ := relay_root G r hn out h
  refine ⟨?_,_,run,relay_unpack _ _ _⟩
  have x := exact_reply G r hn _ run
  have a := (sap_room G r hn).1
  have b : (binaryWork G r)^2 ≤ ((n+524288)^clockStages r)^14 := by
    exact (Nat.pow_le_pow_left (binaryWork_le G r) 2).trans
      (Nat.pow_le_pow_right (by positivity) (by decide))
  simp only [clockCap,relaySuffix,List.length_reverse,List.length_append,handoffInput,
    state_pair,clockBase,List.length_replicate,List.length_nil] at x ⊢
  omega

def relayTrials (G : SignedGraph (Fin n)) (r : ℕ) :=
  sparseTrials (fun i => List.mem_finRange i) (List.nodup_finRange n) G.pos G.neg r n

theorem relay_graph (G : SignedGraph (Fin n)) (r : ℕ) :
    FrontOK (frontGraph G.pos G.neg) (relayTrials G r) ∧
    ∀ out, RootResult ((relayTrials G r).map SparseTrial.key) (relaySuffix n) out ↔
      RootResult (graphKeys (List.finRange n) G.pos G.neg r n) (relaySuffix n) out := by
  obtain ⟨ok,eq⟩ := front_graph G.pos G.neg r n le_rfl
  refine ⟨ok,fun out => ?_⟩
  rw [relayTrials,eq]

theorem relay_cost (P T U : Polynomial ℕ) (n r : ℕ) :
    handoffCost T U n r + P.eval (clockCap n r) =
      handoffCost (P+T) U n r := by
  rw [handoffCost,handoffCost,Polynomial.eval_add,Nat.add_comm _ (P.eval _),Nat.add_assoc]

#print axioms relay_suffix
#print axioms relay_unpack
#print axioms relay_strip
#print axioms relay_plan
#print axioms relay_root
#print axioms relay_cap
#print axioms relay_graph
#print axioms relay_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
