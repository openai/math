module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Face
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration

/-!
# Integration comparison evaluated on a face section
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FaceData.Section

open Set Filter Topology


open AlgebraicGeometry CategoryTheory Simplicial Betti Analytic Geo

attribute [local irreducible]
  DiffSpace.derived
  DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  Geo.toForm

variable {K : Type} [Field K]
variable {D : FaceData (SchFT K)} {σ : K →+* ℂ}
variable (s : D.Section (singDiagram (SFT.anFunctor (Sp.pt σ))))

/-- Simplex of the section. -/
abbrev atSing (i : D.Idx) : C(simplex i.1, (D.obj i).pt (Sp.pt σ)) := s.atSimplex i.2

variable (hs : ∀ i, SmoothSimplex (s.atSing i))

def smoothSection : D.Section (smoothSingDiagram (SFT.anPlotFunctor (Sp.pt σ))) where
  atSimplex i := ⟨s.atSimplex i, hs ⟨_, i⟩⟩
  compat i a := Subtype.ext (s.compat i a)

/-- On restricting to smooth simplices we can use a smooth section as before. -/
lemma evalH_smooth {A : Type} [AddCommGroup A] (x : D.cell.HB (Sp.pt σ) A 0) :
    (s.smoothSection hs).evalH
      ((D.cell.cohNat (viaRestrictSmooth (SFT.anPlotFunctor (Sp.pt σ)) A)).H 0 x)
    = s.evalH x :=
  (s.smoothSection hs).evalH_map (smoothSingIncl _) x

theorem evalH_period_fromForms [Geo.Comparison]
    (hd : ∀ i, Smooth (D.cell.X i).π)
    {ω : (D.cell.coh (NΓ K)).E 0} (hω : (D.cell.coh (NΓ K)).Cycle ω) :
    s.evalH (D.cell.period σ 0 (D.cell.fromForms 0 ((D.cell.coh (NΓ K)).cl ω))) =
      ∑ i : D.Idx, weight i.1 •
        Form.integrate ⟨s.atSing i, hs i⟩ (asForm σ (ω.val i i.1)) := by
  rw [← evalH_smooth s hs, D.cell.viaRestrictSmooth_period_fromForms σ hd, Cx.Hom.H_cl _ hω]
  rw [evalH_cl _ (hω.map _), eval_apply]
  rfl

end OAI.NumberTheory.Transcendence.FaceData.Section
