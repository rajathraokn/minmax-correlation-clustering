import CorrelationClustering.AstraChildWords

/-!
# The controllers' own work in the word programs

Claude Code, 14 December 2026. `History.simulate_spec` charges memory traffic
only; the work a controller does between requests is excluded. This module adds
an accounting charge for that work and bounds it along every run.

* `simControl` follows `simulate` and sums `fee s` over the states that issue
  a request. `simControl_le` bounds it by `k * C` when an invariant holds
  initially, survives every step and every reply, and keeps `fee ≤ C`.
* `compileFee` prices the compiled controller. On each bit request it pays
  `bitFee w b`: an address increment and a test of the bit position, each
  priced at `w+1`, plus an accumulator update priced at `b+1`. On each word
  request it also pays `wordFee w = (w+1)^2`, a shift-and-add multiplication
  for the base address, and the program's own fee. `compile_control` bounds it
  given a word-level invariant.
* `findFee` prices quick-find Kruskal: comparing the replies (`b+1` each) and
  inserting a forest edge, priced as a scan of the forest with two vertex tests
  per edge, as in `sweepControl`. `FindInv` keeps the forest no larger than the
  number of pairs. `kruskal_control` and `kruskal_total` combine this with
  `kruskal_tape`.
* `labels_control` prices the label store and read of `labels_tape`.

These are accounting functions; the programs do not compute them.
-/

namespace CorrelationClustering.Astra.Exec.Bits.Words
open History

/-! ## Charging a controller along `simulate` -/

section Generic
variable {w : ℕ} {σ : Type*}

def simControl (step : Controller w σ) (fee : σ → ℕ) : ℕ → σ → Tape → ℕ
  | 0, _, _ => 0
  | k+1, s, h =>
    match step s with
    | none => 0
    | some (q,next) =>
      let a := access h q
      fee s + simControl step fee k (next a.1.1) a.1.2

theorem simControl_le (step : Controller w σ) (fee : σ → ℕ) (Inv : σ → Prop) (C : ℕ)
    (pres : ∀ s q next, step s = some (q,next) → Inv s → ∀ r, Inv (next r))
    (cap : ∀ s, Inv s → fee s ≤ C) :
    ∀ k s h, Inv s → simControl step fee k s h ≤ k*C := by
  intro k
  induction k with
  | zero => intro s h _; simp [simControl]
  | succ k ih =>
    intro s h hs
    cases e : step s with
    | none => simp [simControl,e]
    | some p =>
      obtain ⟨q,next⟩ := p
      simp only [simControl,e]
      have a := cap s hs
      have b := ih (next (access h q).1.1) (access h q).1.2 (pres s q next e hs _)
      rw [Nat.succ_mul]
      omega

end Generic

/-! ## The compiled controller -/

section Compiled
variable {N w : ℕ} {σ : Type*}

/-- Address increment, bit-position test and accumulator update. -/
def bitFee (w b : ℕ) := 2*(w+1) + (b+1)
/-- Shift-and-add multiplication for the base address of a new word. -/
def wordFee (w : ℕ) := (w+1)*(w+1)

def compileFee (w b : ℕ) (fee : σ → ℕ) : Phase N σ → ℕ
  | .idle s => fee s + wordFee w + bitFee w b
  | .busy .. => bitFee w b

def PhaseInv (Inv : σ → Prop) : Phase N σ → Prop
  | .idle s => Inv s
  | .busy _ _ _ _ next => ∀ r, Inv (next r)

theorem after_inv (Inv : σ → Prop) (b : ℕ) (i : Fin N) (v : Option ℕ) (j acc : ℕ)
    (next : ℕ → σ) (h : ∀ r, Inv (next r)) (r : Bool) :
    PhaseInv Inv (after b i v j acc next r) := by
  unfold after
  dsimp only
  split
  · exact h
  · exact h _

theorem compile_control (base b : ℕ) (P : Program N σ) (fee : σ → ℕ) (Inv : σ → Prop) (K : ℕ)
    (pres : ∀ s q next, P s = some (q,next) → Inv s → ∀ r, Inv (next r))
    (cap : ∀ s, Inv s → fee s ≤ K) (k : ℕ) (s : σ) (h : Tape) (hs : Inv s) :
    simControl (compile (w := w) base b P) (compileFee w b fee) k (.idle s) h ≤
      k * (K + wordFee w + bitFee w b) := by
  apply simControl_le _ _ (PhaseInv Inv) _ _ _ k (.idle s) h hs
  · intro st q next e hst r
    cases st with
    | idle s =>
      cases es : P s with
      | none => simp [compile,es] at e
      | some p =>
        obtain ⟨⟨i,v⟩,nx⟩ := p
        simp only [compile,es,Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨_,rfl⟩ := e
        exact after_inv Inv b i v 0 0 nx (pres s _ nx es hst) r
    | busy i v j acc nx =>
      simp only [compile,Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨_,rfl⟩ := e
      exact after_inv Inv b i v j acc nx hst r
  · intro st hst
    cases st with
    | idle s =>
      have := cap s hst
      simp only [compileFee]
      omega
    | busy => simp only [compileFee]; omega

end Compiled

/-! ## Quick-find Kruskal -/

section Find
variable {n : ℕ}

/-- Charged at the state that issues the request. The second read pays for
comparing the two replies and for inserting the edge into the forest. A store
pays for comparing the label it read with `rb`. -/
def findFee (n b : ℕ) : FindState n → ℕ
  | .pair _ _ => 1
  | .second _ _ F _ _ => (b+1) + (F.card+1)*(2*vertexFee n) + 1
  | .relabel .. => 1
  | .store .. => (b+1) + 1

def FindInv (M : ℕ) : FindState n → Prop
  | .pair ps F => F.card + ps.length ≤ M
  | .second _ ps F _ _ => F.card + ps.length + 1 ≤ M
  | .relabel ps F _ _ _ _ => F.card + ps.length ≤ M
  | .store ps F _ _ _ _ _ => F.card + ps.length ≤ M

def findCap (n b M : ℕ) := (b+1) + (M+1)*(2*vertexFee n) + 1

theorem resume_inv (M : ℕ) (ps : List (Fin n × Fin n)) (F : Finset (Sym2 (Fin n))) (ra rb : ℕ)
    (rest : List (Fin n)) (h : F.card + ps.length ≤ M) : FindInv M (resume ps F ra rb rest) := by
  cases rest <;> exact h

theorem find_pres (vs : List (Fin n)) (M : ℕ) :
    ∀ s q next, findProgram vs s = some (q,next) → FindInv M s → ∀ r, FindInv M (next r) := by
  intro s q next e hs r
  cases s with
  | pair ps F =>
    cases ps with
    | nil => simp [findProgram] at e
    | cons p ps =>
      obtain ⟨a,b⟩ := p
      simp only [findProgram,Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨_,rfl⟩ := e
      simp only [FindInv,List.length_cons] at hs ⊢
      omega
  | second b ps F a ra =>
    simp only [findProgram,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨_,rfl⟩ := e
    simp only [FindInv] at hs
    dsimp only
    split
    · simp only [FindInv]; omega
    · apply resume_inv
      have := Finset.card_insert_le s(a,b) F
      omega
  | relabel ps F ra rb x rest =>
    simp only [findProgram,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨_,rfl⟩ := e
    exact hs
  | store ps F ra rb x rest v =>
    simp only [findProgram,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨_,rfl⟩ := e
    exact resume_inv M ps F ra rb rest hs

theorem find_cap (b M : ℕ) (s : FindState n) (hs : FindInv M s) : findFee n b s ≤ findCap n b M := by
  unfold findCap
  cases s with
  | pair => simp only [findFee]; omega
  | second _ ps F _ _ =>
    simp only [findFee]
    simp only [FindInv] at hs
    have : (F.card+1)*(2*vertexFee n) ≤ (M+1)*(2*vertexFee n) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  | relabel => simp only [findFee]; omega
  | store => simp only [findFee]; omega

/-- The controller charge of the Kruskal run in `kruskal_tape`. -/
theorem kruskal_control {vs : List (Fin n)} (ps : List (Fin n × Fin n)) (h : Tape) :
    let b := labelWidth n
    let w := (n*b).size
    let k := ps.length*(2+2*vs.length)
    simControl (compile (w := w) 0 b (findProgram vs)) (compileFee w b (findFee n b)) (k*b)
      (.idle (.pair ps ∅)) h ≤ k*b*(findCap n b ps.length + wordFee w + bitFee w b) := by
  intro b w k
  exact compile_control 0 b (findProgram vs) (findFee n b) (FindInv ps.length)
    (findCap n b ps.length) (find_pres vs ps.length) (find_cap b ps.length) (k*b) _ h
    (by simp [FindInv])

/-- Memory traffic plus controller work for loading the identity table and
running quick-find Kruskal, as in `kruskal_tape`. -/
theorem kruskal_total {vs : List (Fin n)} (all : ∀ x, x ∈ vs) (ps : List (Fin n × Fin n)) :
    let b := labelWidth n
    let w := (n*b).size
    let k := ps.length*(2+2*vs.length)
    let st := simulate (compile (w := w) 0 b (storeLabels (fun x : Fin n => some x))) (n*b)
      (.idle (List.finRange n)) []
    let kr := simulate (compile (w := w) 0 b (findProgram vs)) (k*b) (.idle (.pair ps ∅)) st.1.2
    let c1 := simControl (compile (w := w) 0 b (storeLabels (fun x : Fin n => some x)))
      (compileFee w b (fun _ => b+2)) (n*b) (.idle (List.finRange n)) []
    let c2 := simControl (compile (w := w) 0 b (findProgram vs)) (compileFee w b (findFee n b))
      (k*b) (.idle (.pair ps ∅)) st.1.2
    kr.1.1 = .idle (.pair [] (kruskal ps ∅ id).1) ∧
      st.2 + kr.2 + c1 + c2 ≤ History.fee w (n*b) + (k*b*(n*b*(w+1)+k*b*(w+1)+w+3)+1) +
        n*b*(b+2+wordFee w+bitFee w b) + k*b*(findCap n b ps.length + wordFee w + bitFee w b) := by
  intro b w k st kr c1 c2
  obtain ⟨e,_,_,s1,s2⟩ := kruskal_tape all ps
  have h1 : c1 ≤ n*b*(b+2+wordFee w+bitFee w b) :=
    compile_control 0 b _ (fun _ => b+2) (fun _ => True) (b+2) (fun _ _ _ _ _ _ => trivial)
      (fun _ _ => le_rfl) (n*b) _ [] trivial
  have h2 : c2 ≤ k*b*(findCap n b ps.length + wordFee w + bitFee w b) :=
    kruskal_control ps st.1.2
  have s1' : st.2 ≤ History.fee w (n*b) := s1
  have s2' : kr.2 ≤ k*b*(n*b*(w+1)+k*b*(w+1)+w+3)+1 := s2
  exact ⟨e,by omega⟩

/-- With `m` listed vertices and at most `m^2` pairs, as in `sortedPairs_le`,
the whole Kruskal charge is at most `(m+2)^12`. -/
theorem kruskal_total_le {vs : List (Fin n)} (all : ∀ x, x ∈ vs) (ps : List (Fin n × Fin n))
    (hp : ps.length ≤ vs.length^2) :
    let b := labelWidth n
    let w := (n*b).size
    let k := ps.length*(2+2*vs.length)
    History.fee w (n*b) + (k*b*(n*b*(w+1)+k*b*(w+1)+w+3)+1) +
        n*b*(b+2+wordFee w+bitFee w b) + k*b*(findCap n b ps.length + wordFee w + bitFee w b) ≤
      (vs.length+2)^12 := by
  intro b w k
  set m := vs.length with hm
  have hn : n ≤ m := by
    have := List.toFinset_card_le vs
    have u : (Finset.univ : Finset (Fin n)) ⊆ vs.toFinset := fun x _ => List.mem_toFinset.mpr (all x)
    have := Finset.card_le_card u
    simp only [Finset.card_univ,Fintype.card_fin] at this
    omega
  have hb : b ≤ m+1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hnb : n*b ≤ m*(m+1) := Nat.mul_le_mul hn hb
  have hw : w ≤ m*(m+1) := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hnb
  have hk : k ≤ m^2*(2+2*m) := Nat.mul_le_mul_right _ hp
  have hv : vertexFee n ≤ 2*m+3 := by
    unfold vertexFee
    have := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := n)))
    omega
  have hkb : k*b ≤ m^2*(2+2*m)*(m+1) := Nat.mul_le_mul hk hb
  have hcap : findCap n b ps.length ≤ (m+2) + (m^2+1)*(2*(2*m+3)) + 1 := by
    unfold findCap
    have := Nat.mul_le_mul (show ps.length+1 ≤ m^2+1 by omega) (Nat.mul_le_mul_left 2 hv)
    omega
  unfold History.fee wordFee bitFee
  calc _ ≤ m*(m+1)*(m*(m+1)*(m*(m+1)+1)+m*(m+1)+3)+1 +
        (m^2*(2+2*m)*(m+1)*(m*(m+1)*(m*(m+1)+1)+m^2*(2+2*m)*(m+1)*(m*(m+1)+1)+m*(m+1)+3)+1) +
        m*(m+1)*((m+1)+2+(m*(m+1)+1)*(m*(m+1)+1)+(2*(m*(m+1)+1)+(m+1+1))) +
        m^2*(2+2*m)*(m+1)*(((m+2) + (m^2+1)*(2*(2*m+3)) + 1) + (m*(m+1)+1)*(m*(m+1)+1) +
          (2*(m*(m+1)+1)+(m+1+1))) := by
        gcongr
    _ ≤ (m+2)^12 := by ring_nf; omega

/-- Controller work of the label store and one read in `labels_tape`. -/
theorem labels_control (lab : Fin n → Option (Fin n)) (x : Fin n) (h : Tape) :
    let b := labelWidth n
    let w := (n*b).size
    simControl (compile (w := w) 0 b (storeLabels lab)) (compileFee w b (fun _ => b+2)) (n*b)
        (.idle (List.finRange n)) [] +
      simControl (compile (w := w) 0 b (readLabel x)) (compileFee w b (fun _ => 1)) b
        (.idle none) h ≤
      n*b*(b+2+wordFee w+bitFee w b) + b*(1+wordFee w+bitFee w b) := by
  intro b w
  have h1 := compile_control (w := w) 0 b (storeLabels lab) (fun _ => b+2) (fun _ => True) (b+2)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ => le_rfl) (n*b) (List.finRange n) [] trivial
  have h2 := compile_control (w := w) 0 b (readLabel x) (fun _ => 1) (fun _ => True) 1
    (fun _ _ _ _ _ _ => trivial) (fun _ _ => le_rfl) b none h trivial
  omega

end Find

#print axioms simControl_le
#print axioms compile_control
#print axioms find_pres
#print axioms kruskal_control
#print axioms kruskal_total
#print axioms kruskal_total_le
#print axioms labels_control
end CorrelationClustering.Astra.Exec.Bits.Words
