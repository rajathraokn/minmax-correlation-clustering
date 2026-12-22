import Polylog.BoxWord
import Polylog.Peak

namespace Polylog.Exact.UnitBox

/-- Only the yes bit is used. There is no requirement on malformed inputs. -/
def Decides (f : Word → Word) :=
  ∀ q : Question, f (encode q) = [true] ↔ Feasible q

theorem batch_length (xs : List Word) {L : ℕ} (ht : ∀ v ∈ xs, v.length ≤ L) :
    (xs.map List.length).sum ≤ xs.length * L := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    have h := ih (fun w hw => ht w (List.mem_cons_of_mem _ hw))
    have l := ht v (List.mem_cons_self ..)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

end Polylog.Exact.UnitBox

namespace Polylog.Shared.LP.Model
open Exact Exact.Faces
open Exact.UnitBox (Word)
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m h : ℕ)

def bitsPerEntry (r n h : ℕ) :=
  Program.boxBits (r+n) n (r + (2*(r+n)+1) + n) (Clear.digits n h)

def bitsPerQuery (r n h : ℕ) := UnitBox.sizeCap (askRows r n) n (bitsPerEntry r n h)
def queryLimit (r n h : ℕ) := Gram.capBits (r+n) n (Clear.digits n h) + (r+n) + 2

def message (q : D.Ask m) := UnitBox.encode (D.asBox m q)

theorem message_size (q : D.Ask m)
    (ht : q.Height (2^bitsPerEntry (D.dataRows m).length (Fintype.card (D.Col m)) h)) :
    (D.message m q).length ≤ bitsPerQuery (D.dataRows m).length (Fintype.card (D.Col m)) h := by
  have b := UnitBox.encode_length
    (UnitBox.pack_small (D.queryRows m) (orderKeys (D.dataRows m)) q ht)
  change (D.message m q).length ≤ UnitBox.sizeCap (D.queryRows m).length
    (orderKeys (D.dataRows m)).length _ at b
  rw [D.queryRows_length,D.key_length] at b
  exact b

variable (run : UnitBox.Question → Bool)

def transcript : List Word :=
  (D.logCalls m run).2.map fun c =>
    D.message m ((D.integral m).box (D.cap m) c.1 c.2)

/-- Covers every question sent in the scan and bisection, including rejected
queries. Arbitrary bit replies satisfy these bounds. -/
theorem transcript_size (ht : D.DenseHeight m h) :
    let n := Fintype.card (D.Col m)
    let r := (D.dataRows m).length
    let l := D.transcript m run
    l.length ≤ queryLimit r n h ∧ (∀ w ∈ l, w.length ≤ bitsPerQuery r n h) ∧
      (l.map List.length).sum ≤ queryLimit r n h * bitsPerQuery r n h := by
  let n := Fintype.card (D.Col m)
  let r := (D.dataRows m).length
  have b := D.logCalls_bound m run ht
  have len : (D.transcript m run).length ≤ queryLimit r n h := by
    rw [transcript,List.length_map]
    exact b.1
  have short (w) (hw : w ∈ D.transcript m run) : w.length ≤ bitsPerQuery r n h := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
    exact D.message_size m h _ (b.2 c hc)
  exact ⟨len,short,(UnitBox.batch_length _ short).trans (Nat.mul_le_mul_right _ len)⟩

end Polylog.Shared.LP.Model
