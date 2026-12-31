module

public import OAI.NumberTheory.Langlands.UnipMeasure
public import OAI.NumberTheory.Langlands.MGL.HaarDefs
public import OAI.NumberTheory.Langlands.Adele.Haar

/-!
# Adelic unipotent quotients

Measures on the rational quotient of the adelic unipotent radical, and on N\GL.
As with `qHaar`, the measures are represented on the group itself.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands

namespace Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  (F : Type) [Field F] [NumberField F]

/-- Rational inclusion on the radical. -/
abbrev unipotentRat : s.unipotent F →* s.unipotent (Adele F) :=
  s.unipotentMap (algebraMap F (Adele F))

/-- Measure on the quotient of adelic radical by rational points. -/
abbrev unipotentDHaar : Measure (s.unipotent (Adele F)) :=
  dQHaar (s.unipotentRat F) (s.unipotentHaar (Adele.haar F))

end Blocks

namespace MGL

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

/-- Measure on N(F)\N(A). -/
abbrev unipDHaar : Measure (unip n (Adele F)) :=
  (Blocks.ones n).unipotentDHaar F

/-- Adelic quotient measure on N\GL. -/
abbrev unipAdelQ : Measure (MGL n (Adele F)) :=
  qHaar (unip n (Adele F)).subtype (unipHaar n (Adele.haar F)) (adelHaar n F)

end MGL
end OAI.NumberTheory.Langlands
