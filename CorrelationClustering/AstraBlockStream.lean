import CorrelationClustering.AstraDigitStream

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ ι α : Type*}

/-- Store just the payload in the order of the key list. Repeated keys
occupy repeated positions. The decoder shares the list with the caller. -/
def putSeries (write : α → StreamBits → StreamBits) :
    List (κ × α) → StreamBits → StreamBits
  | [], s => s
  | (_,x)::xs, s => write x (putSeries write xs s)

def takeSeries (read : StreamBits → α × StreamBits) :
    List κ → StreamBits → List (κ × α) × StreamBits
  | [], s => ([],s)
  | j::js, s =>
    let x := read s
    let y := takeSeries read js x.2
    ((j,x.1)::y.1,y.2)

theorem series_spec {write : α → StreamBits → StreamBits} {read : StreamBits → α × StreamBits}
    (ks : List κ) (f : κ → α) (h : ∀ i s, read (write (f i) s) = (f i,s)) (s : StreamBits) :
    let t := ks.map fun i => (i,f i)
    takeSeries read ks (putSeries write t s) = (t,s) := by
  induction ks with
  | nil => rfl
  | cons j js ih => simp only [List.map_cons,putSeries,takeSeries,h,ih]

theorem series_length (write : α → StreamBits → StreamBits) (ks : List κ)
    (f : κ → α) {b : ℕ} (h : ∀ i s, (write (f i) s).length ≤ b+s.length) (s : StreamBits) :
    (putSeries write (ks.map fun i => (i,f i)) s).length ≤ ks.length*b+s.length := by
  induction ks with
  | nil => simp [putSeries]
  | cons j js ih =>
    rw [List.map_cons,putSeries,List.length_cons,Nat.succ_mul]
    exact (h j _).trans (by omega)

def putBlock (write : α → StreamBits → StreamBits) (t : List (ι × List (κ × α))) :=
  putSeries (putSeries write) t

def takeBlock (read : StreamBits → α × StreamBits) (is : List ι) (ks : List κ) :=
  takeSeries (takeSeries read ks) is

theorem block_spec {write : α → StreamBits → StreamBits} {read : StreamBits → α × StreamBits}
    (is : List ι) (ks : List κ) (f : ι → κ → α)
    (h : ∀ x s, read (write x s) = (x,s)) (s : StreamBits) :
    let t := is.map fun i => (i,ks.map fun j => (j,f i j))
    takeBlock read is ks (putBlock write t s) = (t,s) :=
  series_spec is _ (fun i u => series_spec ks (f i) (fun _ => h _) u) s

theorem block_length (write : α → StreamBits → StreamBits)
    (is : List ι) (ks : List κ) (f : ι → κ → α)
    {b : ℕ} (h : ∀ i j s, (write (f i j) s).length ≤ b+s.length) :
    let t := is.map fun i => (i,ks.map fun j => (j,f i j))
    (putBlock write t []).length ≤ is.length*ks.length*b := by
  rw [mul_assoc]
  exact series_length _ is _ (fun i => series_length write ks (f i) (h i)) []

@[noinline] def shuttle (ks : List κ) (t : GridWords κ) :=
  let bits := putBlock putFraction t []
  ((takeBlock takeFraction ks ks bits).1,3*bits.length + 2*(ks.length^2+ks.length))

theorem shuttle_eq (ks : List κ) (A : Words κ) :
    (shuttle ks (rowsOf ks A)).1 = rowsOf ks A :=
  congrArg Prod.fst (block_spec ks ks A takeFraction_spec [])

theorem grid_length (ks : List κ) (A : Elim.Mat κ) {w : ℕ} (h : ∀ i j, Width w (A i j)) :
    (putBlock putFraction (rowsOf ks (encodeMat A)) []).length ≤ ks.length^2*(4*w+7) := by
  rw [sq]
  exact block_length _ ks ks _ (fun i j => putFraction_length (h i j))

#print axioms shuttle_eq
#print axioms grid_length
end CorrelationClustering.Astra.Exec.Bits
