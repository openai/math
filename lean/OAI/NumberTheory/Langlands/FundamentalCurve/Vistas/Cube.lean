module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.API
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Framed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Corner

/-!
# Measured cube and frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open Gram MeasureTheory
open scoped Ac


abbrev Two (d : ℕ) := Pair d
abbrev Three (d : ℕ) := Fin d ⊕ Two d
abbrev Four (d : ℕ) := Two d ⊕ Two d

def e12 (d) : Two d ↪ Three d := .sumMap (.refl _) .inl
def e13 (d) : Two d ↪ Three d := .sumMap (.refl _) .inr
def e24 (d) : Two d ↪ Four d := .sumMap .inr .inr

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  {A : Type}

abbrev Tape (B : C) (Y : Type) [MeasurableSpace Y] :=
  (WireSys.ofCategory C).Label B Y

/-- Cube of physical meters reading the measured Gram experiment. -/
structure Cube (d : ℕ) [NeZero d] (D : Data A) (B : C) where
  one : Tape B (D.W (Fin d))
  two : Tape (B ⊗ₒ B) (D.W (Two d))
  three : Tape (B ⊗ₒ B ⊗ₒ B) (D.W (Three d))
  four : Tape ((B ⊗ₒ B) ⊗ₒ (B ⊗ₒ B)) (D.W (Four d))

variable {d : ℕ} [NeZero d] {D : Data A} {B : C}

/-- Cube marginals. No composition of the pullbacks assumed. -/
structure Cube.Valid (g : Cube d D B) : Prop where
  one : g.one.law = D.law (Fin d)
  two : g.two.law = D.law (Two d)
  three : g.three.law = D.law (Three d)
  four : g.four.law = D.law (Four d)
  l : g.two.Read (g.one.cyl B) (D.pull .inl)
  r : g.two.Read (g.one.lcyl B) (D.pull .inr)

  tl : g.three.Read (g.one.cyl _) (D.pull .inl)
  t12 : g.three.Read (g.two.cyl12 B) (D.pull (e12 d))
  t23 : g.three.Read (g.two.lcyl B) (D.pull .inr)
  t13 : g.three.Read (g.two.cyl13 B) (D.pull (e13 d))
  fl : g.four.Read (g.two.cyl _) (D.pull .inl)
  fr : g.four.Read (g.two.lcyl _) (D.pull .inr)
  f24 : g.four.Read (Spec.edge24 g.two B B) (D.pull (e24 d))

end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas
