import CorrelationClustering.AstraDeviceTemplates

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem template_finish (w : ℕ) (u t v : Tape) :
    drive templates (2*w+5) (.start,[],pushChunk u (false::t),blanks (w+1),v) =
      some (.load,unary (w+1),false::protect (u ++ (false::true::blanks w)).reverse t,[],v) := by
  have h := template_rest w [true] (true::true::true::false::pushChunk u (false::t)) v
  rw [show unary w ++ [true] = unary (w+1) by symm; exact List.replicate_add ..] at h
  have eq : protect (u ++ (false::true::blanks w)).reverse t =
      pushChunk (blanks w) (true::true::true::false::pushChunk u (false::t)) := by
    rw [tagged_protect]
    change pushChunk (u ++ ([false,true] ++ blanks w)) (false::t) = _
    rw [push_chunk,push_chunk]
    rfl
  rw [eq,show 2*w+5 = 2*w+1+4 by omega]
  exact h

#print axioms template_finish
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def templateInput (n : ℕ) (t : Tape) :=
  protect (passTail n).reverse (protect (idTail n).reverse t)

theorem template_run (hn : 0 < n) (x t v : Tape) :
    let u := idChunks (List.finRange n)
    Stops templates (.start,[],pushChunk u (false::t),wordBits (n := n) none,protect x.reverse v)
      (.done,[],templateInput n t,x,unary (labelWidth n) ++ (false::v))
      (4*labelWidth n+2*x.length+7) := by
  intro u
  obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero (labelWidth_pos n).ne'
  obtain ⟨z,p,d⟩ := default_bits hn w hw
  have g := template_finish w u t (protect x.reverse v)
  rw [show u ++ (false::true::blanks w) = idTail n from d.symm] at g
  let a := protect (idTail n).reverse t
  have l := template_load x.reverse (unary (w+1)) (false::a) [] v
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at l
  have h := template_pass (w+1) (true::false::false::a) x (false::v)
  have e : templateInput n t = pushChunk (blanks (w+1)) (true::false::false::a) := by
    rw [templateInput,p,tagged_protect]
    change pushChunk ([false] ++ blanks (w+1)) (false::a) = _
    rw [push_chunk]
    rfl
  rw [z,e,hw,show 4*(w+1)+2*x.length+7 = (2*w+5)+(2*x.length+3+(2*(w+1)+1)) by omega]
  exact stops_after g (stops_after l h)

#print axioms template_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def buildTails := seqTable addresses templates (fun _ => TemplatePC.start)
def tailsTime (n : ℕ) (x : Tape) :=
  addressTime n+1+(4*labelWidth n+2*x.length+7)

/-- The input contains a vertex count and one width field. Neither
the identity rows nor the two record defaults are supplied. -/
theorem template_build (hn : 0 < n) (x t v : Tape) :
    Stops buildTails (.inl (.inl .start),unary n,t,wordBits (n := n) none,protect x.reverse v)
      (.inr .done,[],templateInput n t,x,unary (labelWidth n) ++ (false::v))
      (tailsTime n x) := by
  exact seq_stops (q := templates) (fun _ => TemplatePC.start)
    (address_run n t (protect x.reverse v)) (template_run hn x t v)

#print axioms template_build
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
