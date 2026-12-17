import CorrelationClustering.AstraLiveCuts

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face Code
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] [DecidableEq ι] [Fintype ι]
variable {cmp : κ → κ → Bool × ℕ} {priceKey : ℕ}

def liveQuestion (cmp : κ → κ → Bool × ℕ) (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι)
    (u : Settings) (s : Finset ι) :=
  let z := liveCuts cmp ks (-(paired A s)) (-(target b s)) M ([false,true].product is)
    u.precision u.step u.rounds 0 (Cut.start κ)
  (z.1.1.1.isSome,z.1.1.2+z.1.2+z.2)

def liveMeter (cmp : κ → κ → Bool × ℕ) (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) :=
  let u := prepare (Fintype.card (Bool × ι)) (Fintype.card κ) M
  let z := meter (liveQuestion cmp ks A b M is u.1) is ∅
  (z.1,z.2+u.2)

theorem liveMeter_spec (ok : KeyCost cmp priceKey) (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι)
    {H : ℕ} (big : 4096 ≤ H) (hm : Fintype.card (Bool × ι) ≤ H) (hp : Fintype.card κ ≤ H)
    (hc : M ≤ H) (pos : 1 ≤ M) (lim : steps ι κ M ≤ H) (len : is.length ≤ H)
    (key : ks.length ≤ H) (all : ∀ j, j ∈ ks)
    (small : ∀ l j, |A l j| ≤ M) (bound : ∀ l, |b l| ≤ M) (path : Queries ks A b M is) :
    let z := liveMeter cmp ks A b M is
    let y := meter (wordQuestion ks A b M is) is ∅
    z.1 = y.1 ∧ z.2 ≤ y.2 + H^183 := by
  let m := Fintype.card (Bool × ι)
  let p := Fintype.card κ
  let f := liveQuestion cmp ks A b M is (settings m p M)
  have each (s : Finset ι) :
      (f s).1 = (wordQuestion ks A b M is s).1 ∧
      (f s).2 ≤ (wordQuestion ks A b M is s).2 + steps ι κ M * H^180 := by
    have sm (l j) : |(-(paired A s)) l j| ≤ M := by simpa using paired_bound A s M small l j
    have bd (l) : |(-(target b s)) l| ≤ M := by
      simp only [Pi.neg_apply,abs_neg,target,Face.sign]
      split <;> simpa using bound l.2
    obtain ⟨eq,le⟩ := liveCuts_spec ok ks (-(paired A s)) (-(target b s)) M
      ([false,true].product is) (steps ι κ M) 0 (Cut.start κ) (by omega : 512 ≤ H) hm hp hc
      (by rwa [zero_add]) key all pos sm bd (path s)
    unfold steps at eq
    simp only [f,liveQuestion,wordQuestion,settings,steps,m,p,eq]
    exact ⟨trivial,Nat.add_le_add_left le _⟩
  obtain ⟨eq,le⟩ := meter_add _ _ _ each is ∅
  have two : 2 ≤ H := by omega
  have x : H^180 ≤ H^180 := le_rfl
  have cost := Rate.plus two (Rate.times (Rate.small len) (Rate.times (Rate.small lim) x))
    (prepare_cost big hm hp hc pos)
  simp only [liveMeter,prepare_eq _ _ _ pos]
  refine ⟨eq,(Nat.add_le_add_right le _).trans ?_⟩
  rw [add_assoc]
  exact Nat.add_le_add_left cost _

def gramCode (m M : ℕ) := lit m * (lit M + lit M + lit 1)
def recoverCode (m p M : ℕ) := detCode p (lit m * power (lit M) 2)

omit [Fintype κ] [Fintype ι] in
def liveGram (ks : List κ) (ids : List ι) (w : ℕ) (T : Matrix ι κ ℤ) (c : ι → ℤ) :=
  let dot := fun u v : ι → ℤ =>
    ((accumulate w (fun j => word (u j)) (fun j => word (v j)) ids.dedup).1.1 : ℚ)
  let col := fun j l => T l j
  ((Elim.table ks (Matrix.of fun i j => dot (col i) (col j))).1,
    (Elim.store ks 0 fun j => dot (col j) c).1)

def liveRecover (cmp : κ → κ → Bool × ℕ) (ks : List κ) (ids : List ι) (M : ℕ) (T : Matrix ι κ ℤ) (c : ι → ℤ) :=
  let m := Fintype.card ι
  let w := (gramCode m M).run
  let d := (recoverCode m (Fintype.card κ) M).run
  let z := liveGram ks ids w.1 T c
  let t := priced ks cmp d.1 z.1 z.2
  ((t.1.1.1.natAbs,fun j => (t.1.2 j).1.natAbs),t.2 + gramFee m ks.length M + (w.2+d.2))

theorem liveRecover_spec (ok : KeyCost cmp priceKey) (ks : List κ) (all : ∀ i, i ∈ ks) (ids : List ι) (M : ℕ) (T : Matrix ι κ ℤ) (c : ι → ℤ)
    {H : ℕ} (big : 2 ≤ H) (hm : Fintype.card ι ≤ H) (hp : Fintype.card κ ≤ H) (hc : M ≤ H) :
    let z := liveRecover cmp ks ids M T c
    let y := gramRecover ks ids M T c
    z.1 = y.1 ∧ z.2 ≤ y.2 + H^40 := by
  have m := leaf big hm
  have p := leaf big hp
  have y := leaf big hc
  have g : Code.Fits H (gramCode (Fintype.card ι) M) 8 :=
    m.mul ((y.add y).add (leaf big (by omega : 1 ≤ H)))
  have d : Code.Fits H (recoverCode (Fintype.card ι) (Fintype.card κ) M) 11 :=
    (p.mul p).add ((m.mul (y.pow big)).mul p)
  have cost := Rate.plus big g.cost.2 d.cost.2
  have gw : (gramCode (Fintype.card ι) M).run.1 = gramBits (Fintype.card ι) M := by
    rw [run_val]; rfl
  have dw : (recoverCode (Fintype.card ι) (Fintype.card κ) M).run.1 =
      Elim.detBits (Fintype.card κ) (Fintype.card ι*M^2) := by
    simp [recoverCode,detCode,Elim.detBits,run_val]
  simp only [liveRecover,priced_eq all ok,gw,dw]
  exact ⟨rfl,Nat.add_le_add_left cost _⟩

#print axioms liveMeter_spec
#print axioms liveRecover_spec
end CorrelationClustering.Astra.Exec.Bits
