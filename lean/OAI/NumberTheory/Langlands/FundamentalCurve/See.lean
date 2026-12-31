module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Reg.Reg

/-!
# Reading past deletion

Evaluation where the pose reads the open via its local ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading
open CategoryTheory Sites

variable {k : Type} [Field k] {L : Type} [Ring L] [Algebra k L]
variable {B C : CommAlgCat.{0} k} (r : Reading k L B)
variable {U : SpecOpen B}

/-- The reading sees this open. -/
abbrev Sees (U : SpecOpen B) : Prop :=
  Reg.Lands r.toLocal U

/-- Extension of reading to an open. -/
def see (h : r.Sees U) : Reading k L (Reg.O U) :=
  r.localize.comp (Reg.evalO r.toLocal h).hom

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
open CategoryTheory Sites Forms

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {B : CommAlgCat.{0} k} (F : Panel K b B) (m : Metering K)

/-- Transverse condition after deletion. -/
def Slim (U : SpecOpen B) (ε : ℝ) (D : Trop k (Reg.O U)) : Prop :=
  ∀ p (h : (F.reading p).Sees U), ((F.reading p).see h).beta m.perp |D| ≤ ε

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
