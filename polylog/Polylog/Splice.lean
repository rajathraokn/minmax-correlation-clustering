import Polylog.Net

/-! A transfer acts on the stored forest. Child domains and their
internal blocks stay fixed even after a later resize of the parent. -/
namespace Polylog.Shared.Net
variable {V I : Type} (q : I → Query V) (Z : Finset V) (T : I → Net V)
    (P : Net V)

def splice : List I → Net V
  | [] => P
  | i :: l => join (splice l) (q i) Z (T i)

def packet (G : Graph V) (B : ℚ) (l : List I) : Packet V I where
  query := q
  body i := (T i).model G B Z
  amount i := (T i).size
  order := l

variable (G : Graph V) (B : ℚ) (Y : Finset V) (l : List I)

theorem splice_model :
    (splice q Z T P l).model G B Y =
      (packet q Z T G B l).transfer (P.model G B Y) := by
  let A := packet q Z T G B l
  suffices ∀ s, (splice q Z T P s).model G B Y =
      A.install (P.model G B Y) s from this l
  intro s
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [splice,model,ih]
    rfl

theorem splice_size :
    (splice q Z T P l).size = P.size + (l.map fun i => (T i).size + 1).sum := by
  induction l with
  | nil => simp [splice]
  | cons i l ih =>
    simp only [splice,size,ih,List.map_cons,List.sum_cons]
    omega

theorem splice_built (h : Built G B Y (P.model G B Y) P.size)
    (ok : (packet q Z T G B l).Valid G B Z) (sub : Z ⊆ Y) :
    Built G B Y ((splice q Z T P l).model G B Y) (splice q Z T P l).size := by
  rw [splice_model,splice_size]
  exact ok.built_transfer h sub

theorem splice_keep {m : ℚ} {x : Matrix V}
    (h : (splice q Z T P l).model G B Y m x) : P.model G B Y m x := by
  rw [splice_model,Packet.transfer,Packet.install_iff] at h
  exact h.1

theorem grow_built {W : Finset V} (sub : Y ⊆ W)
    (h : Built G B Y (P.model G B Y) P.size) :
    Built G B W (P.model G B W) P.size := by
  have eq : P.model G B W = fun m x => Basic G B W m x ∧ P.model G B Y m x := by
    funext m x
    exact propext (resize sub)
  rw [eq]
  exact Built.grow sub h

end Polylog.Shared.Net
