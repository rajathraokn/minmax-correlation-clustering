import CorrelationClustering.AstraDeviceDepthPicked

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem order_set (bad outer : Fin n → Finset (Fin n)) (S : Finset (Fin n)) :
    let xs := List.finRange n
    let pts := enumerate xs S
    let cs := (Ratio.order xs bad outer pts.length pts pts.toFinset).1.1
    cs.toFinset = S ∧ cs.length = S.card := by
  intro xs pts cs
  have eq := (Ratio.order_spec (fun i => List.mem_finRange i) (List.nodup_finRange n)
    bad outer pts.length pts pts.toFinset (H := n+16) (by omega) (by simp)).1
  have perm : cs.Perm pts := by
    unfold cs xs
    rw [eq,(centers_spec ..).1]
    exact orderLoop_perm _ _ _ _ _
  have ext : cs.toFinset = pts.toFinset := by ext; simp [perm.mem_iff]
  exact ⟨ext.trans (enum_eq (fun i => List.mem_finRange i) S),
    perm.length_eq.trans (enumerate_length (fun i => List.mem_finRange i)
      (List.nodup_finRange n) S)⟩

theorem memo_row {A : Type} (f : Fin n → A × ℕ) (g : Fin n → A) (i : Fin n) :
    (meterMemo (List.finRange n) f g).1 i = (f i).1 := by
  simp only [meterMemo,List.map_map,Function.comp_def]
  exact fetch_map (g i) (fun i => (f i).1) _ i (List.mem_finRange i)

theorem ball_row (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (j : ℤ) (u : ℕ) (i c : Fin n) (hc : c ∈ S) :
    c ∈ (indexedBall (List.finRange n) get S j u i).1 ↔ (probeAt get j u i c).1 = true := by
  simp [indexedBall,enumerate,List.mem_map,hc]
  generalize probeAt get j u i c = z
  rcases z with ⟨b,w⟩
  cases b <;> simp [hc]

abbrev QueryCell := Bool × Bool × Bool

def cellProbes (get : Fin n → Fin n → ℚ × ℕ) (j u : ℕ) (i c : Fin n) : QueryCell :=
  let z := (neighbors j).1
  (decide (i = c),(probeAt get z.2 u i c).1,(probeAt get z.1 u i c).1)

def ringPair (d : QueryCell) := (d.2.1,d.2.1 && !d.2.2)

theorem ring_pair (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (j u : ℕ) (i c : Fin n) (hc : c ∈ S) :
    let w := indexedWindow (List.finRange n) get S j u
    ringPair (cellProbes get j u i c) = (maskBit (w.1.2 i) c,maskBit (w.1.1 i) c) := by
  intro w
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
    simp [w,indexedWindow,memo_row,maskBit_iff,Finset.mem_sdiff,
      ball_row get S _ _ i c hc,ringPair,cellProbes]

def probeLine (xs : List QueryCell) : RingRow := (xs.any Prod.fst,xs.map ringPair)

theorem probe_line (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (j u : ℕ) (cs : List (Fin n)) (eq : cs.toFinset = S) (i : Fin n) :
    let w := indexedWindow (List.finRange n) get S j u
    probeLine (cs.map (cellProbes get j u i)) =
      (maskBit S i,ringTests (w.1.1 i) (w.1.2 i) cs) := by
  intro w
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp [probeLine,cellProbes,maskBit_iff,← eq]
  · simp only [probeLine,List.map_map,ringTests]
    apply List.map_eq_map_iff.mpr
    exact fun c hc => ring_pair get S j u i c (by simpa [← eq] using hc)

#print axioms order_set
#print axioms memo_row
#print axioms ball_row
#print axioms ring_pair
#print axioms probe_line
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
