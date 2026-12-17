import CorrelationClustering.AstraDeviceTuringTable

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive BundlePC where
  | first | takeFirst | second | takeSecond | pad | done
  deriving Fintype

def bundleTable : Table BundlePC
  | .first,(_,_,some true,_) => some (.takeFirst,.stay,.stay,.pop,.stay)
  | .takeFirst,(_,_,some b,_) => some (.first,.stay,.push b,.pop,.stay)
  | .first,(_,_,some false,_) => some (.second,.push false,.stay,.pop,.stay)
  | .second,(_,_,some true,_) => some (.takeSecond,.stay,.stay,.pop,.stay)
  | .takeSecond,(_,_,some b,_) => some (.second,.stay,.stay,.pop,.push b)
  | .second,(_,_,some false,_) => some (.pad,.push false,.stay,.pop,.stay)
  | .pad,_ => some (.done,.push false,.stay,.stay,.push false)
  | _,_ => none

theorem bundle_first (x a t z v : Tape) :
    drive bundleTable (2*x.length+1) (.first,a,t,protect x z,v) =
      some (.second,false::a,x.reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+2 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::t)

theorem bundle_second (x a t z v : Tape) :
    drive bundleTable (2*x.length+2) (.second,a,t,protect x z,v) =
      some (.done,false::false::a,t,z,false::(x.reverse ++ v)) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+2 = (2*x.length+2)+2 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::v)

def bundleWord (t v w : Tape) :=
  UnitBox.wirePair t.reverse (UnitBox.wirePair v.reverse w)

def bundleRequest (t v request : Tape) := UnitBox.wirePair request (UnitBox.wirePair t v)

def bundleCap (t v : Tape) (N : ℕ) := 2*N+1+(2*t.length+1+v.length)

theorem bundle_word (t v w : Tape) :
    Stops bundleTable (.first,[],[],bundleWord t v w,[])
      (.done,[false,false,false],t,w,false::v) (2*t.length+1+(2*v.length+2)) := by
  have a := bundle_first t.reverse [] [] (protect v.reverse w) []
  have b := bundle_second v.reverse [false] t w []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at a b
  rw [bundleWord,reply_pair,reply_pair]
  exact ⟨(drive_join _ a _).trans b,rfl⟩

def bundleClose : Table Bool
  | false,_ => some (true,.pop,.pop,.pop,.stay)
  | true,_ => none

theorem bundle_close (y : Tape) :
    Stops bundleClose (false,sealTapes ([],[],[],y) [])
      (true,[],[],[],protect y []) 1 := by exact ⟨rfl,rfl⟩

def bundleLink {Q : Type} [Fintype Q] (p : Table Q) (q : Q) :=
  seqTable (seqTable bundleTable p (fun _ => q)) bundleClose (fun _ => false)

theorem bundle_link {Q : Type} [Fintype Q] {p : Table Q} {q r : Q}
    {t v w y : Tape} {i : ℕ}
    (h : Stops p (q,[false,false,false],t,w,false::v) (r,sealTapes ([],[],[],y) []) i) :
    Stops (bundleLink p q) (.inl (.inl .first),[],[],bundleWord t v w,[])
      (.inr true,[],[],[],protect y []) (2*t.length+2*v.length+i+6) := by
  have g := seq_stops (q := p) (fun _ => q) (bundle_word t v w) h
  rw [show 2*t.length+2*v.length+i+6 = 2*t.length+1+(2*v.length+2)+1+i+1+1 by omega]
  exact seq_stops (q := bundleClose) (fun _ => false) g (bundle_close y)

#print axioms bundle_first
#print axioms bundle_second
#print axioms bundle_word
#print axioms bundle_close
#print axioms bundle_link
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
