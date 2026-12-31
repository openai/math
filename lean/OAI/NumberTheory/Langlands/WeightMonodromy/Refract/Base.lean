module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Reading crystalline rank: integral quotient

`Seam p` is S in P7 two:p:ring. Our scalar denominator is `key p`,
p times the image of [ε]−1.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

variable (p : ℕ) [Fact p.Prime]
def post : AinfC p := WittVector.teichmuller p (Tilt.pFlat p)
def postIdeal : Ideal (AinfC p) := Ideal.span {post p}
abbrev Seam := AinfC p ⧸ postIdeal p
abbrev toSeam : AinfC p →+* Seam p := Ideal.Quotient.mk _
def mu : AinfC p := WittVector.teichmuller p (Tilt.eps p) - 1
def key : Seam p := p * toSeam p (mu p)

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
