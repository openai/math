module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Families with strict normal crossings reduction

We package the geometric hypotheses on a family over a pointed smooth
curve. Used e.g. around the measurement point in paper 1 §M, and at
other punctures for §F. We keep track of multiplicities, so the
degeneration need not itself be strictly semistable.

* `Ncf`: unbundled predicate for "normal crossings family".
* `NcfPair`: also allow horizontal boundary components.
* `NcfDiagram`: for a diagram whose vertex families satisfy `Ncf`
  and whose arrows respect the labelled components.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

variable {T S X : Scheme.{0}} {ι κ : Type}

/-- A smooth curve (`s : S ⟶ T`) with a divisor of punctures (`D`),
all relative to `T`. -/
structure NcfBase (s : S ⟶ T) (D : S.IdealSheafData) : Prop where
  snc : s.SNC (fun _ : Unit => D)
  rdim (x : S) : s.rdim x = 1

/-- Hypotheses on the base and the tuple of multiplicities. -/
structure NcfShape (s : S ⟶ T) (D : S.IdealSheafData)
    (m : ι → ℕ) : Prop where
  base : NcfBase s D
  pos (i : ι) : 0 < m i
  unit (i : ι) (z : T) : IsUnit (m i : T.Os z)

variable [Fintype ι]

/-- A family over a relative curve `S`, smooth away from `D`, with
total space smooth over `T`; the divisor over the punctures is
described by a family of vertical labels and their multiplicities.
The labels (ideal sheaves) are required to form a strict normal
crossings divisor relative to `T`. Each label may have disconnected,
even empty support. Neither properness nor geometric connectedness
is part of the definition. -/
structure Ncf (s : S ⟶ T) (D : S.IdealSheafData) (m : ι → ℕ)
    (f : X ⟶ S) (V : ι → X.IdealSheafData) : Prop where
  shape : NcfShape s D m
  snc : (f ≫ s).SNC V
  divisor : D.comap f = ∏ i, V i ^ m i
  smooth (x : X) : f x ∉ D.support → f.SmoothAt x

/-- Also with horizontal boundary, such that off the punctures there is
strict normal crossings over `S`. -/
structure NcfPair (s : S ⟶ T) (D : S.IdealSheafData) (m : ι → ℕ)
    (f : X ⟶ S) (V : ι → X.IdealSheafData) (E : κ → X.IdealSheafData) : Prop where
  ncf : Ncf s D m f V
  snc : (f ≫ s).SNC (Sum.elim V E)
  relSNC : let U := f ⁻¹ᵁ D.support.compl
           (U.ι ≫ f).SNC (fun j ↦ (E j).comap U.ι)

universe v u

/-- A diagram of projective normal crossings families with fixed label
indexing. All arrows carry each label to the corresponding one.
In applications we use finite index categories. -/
structure NcfDiagram (s : S ⟶ T) (D : S.IdealSheafData) (m : ι → ℕ)
    {J : Type u} [Category.{v} J] (F : J ⥤ SFT S)
    (V : ∀ j, ι → (F.obj j).X.IdealSheafData) : Prop where
  shape : NcfShape s D m
  ncf (j : J) : Ncf s D m (F.obj j).π (V j)
  projective (j : J) : IsProjective (F.obj j).π
  comap {j k : J} (g : j ⟶ k) (i : ι) : (V k i).comap (F.map g).hom = V j i

end AlgebraicGeometry
