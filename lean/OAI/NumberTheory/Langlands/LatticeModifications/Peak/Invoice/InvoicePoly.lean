module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Ceremony
public import OAI.NumberTheory.Langlands.LatticeModifications.Counts

/-!
# Panel payment polynomials
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open MvPolynomial Lab

namespace Invoice
variable {σ τ : Type} {L : Lab σ} {M : Lab τ} {d : Direction L} {e : Direction M}
  (p : Invoice d)

/-- Invoice as a payment polynomial over a new register, via desk hom. -/
def posted (g : d.desk.Hom e.desk) (R : Register e) (X : R.home.C.Obj) : e.desk.Poly :=
  ∑ i ∈ p.s, p.weight i • R.read (g.script (p.script i)) X

lemma eval_posted (g : d.desk.Hom e.desk) (R : Register e) (X) (x) :
    eval x (p.posted g R X) = p.read fun s => eval x (R.read (g.script s) X) := by
  rw [posted,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.smul_eq_C_mul,map_mul,eval_C]

lemma posted_pay (g : d.desk.Hom e.desk) (R : Register e) (X) (a) :
    eval (-rc a) (p.posted g R X) = p.read fun s => R.payAt a (g.script s) X :=
  p.eval_posted g R X _

@[simp] lemma posted_empty (g : d.desk.Hom e.desk) (R : Register e) (X) :
    (empty d).posted g R X = 0 :=
  Finset.sum_empty

end Invoice
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
