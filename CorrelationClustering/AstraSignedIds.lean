import CorrelationClustering.AstraClockScan

namespace CorrelationClustering.Astra.Exec.Bits
variable {ι : Type*}

def emitSign (b : Bool) (tail : List (Bool × ι)) : List ι → List (Bool × ι) × ℕ
  | [] => (tail,0)
  | i::is =>
    let z := emitSign b tail is
    ((b,i)::z.1,z.2+1)

theorem emitSign_spec (b : Bool) (tail : List (Bool × ι)) (is : List ι) :
    emitSign b tail is = (is.map (Prod.mk b) ++ tail,is.length) := by
  induction is <;> simp [emitSign, *]

def signedIds (is : List ι) :=
  let t := emitSign true [] is
  let f := emitSign false t.1 is
  (f.1,t.2+f.2)

theorem signedIds_spec (is : List ι) :
    signedIds is = ([false,true].product is,2*is.length) := by
  simp [signedIds,emitSign_spec,List.product,two_mul]

#print axioms signedIds_spec
end CorrelationClustering.Astra.Exec.Bits
