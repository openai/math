module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveGeometry
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Density

/-! # Compactifying smooth curves -/

public section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

variable [QConnectivity] [QDimension] [Resolution]

lemma IsCurve.sncap {U : SchFT qbar} [IsQuasiProjective U.π] (h : IsCurve U) :
    ∃ X : SNC qbar, X.U = U ∧
      ∃ (I : Type) (_ : Finite I) (d : I → (SFT.base (Sp qbar) ⟶ X.bar)), IsCurveCap d X.j := by
  have := h.smooth
  obtain ⟨X,rfl,_⟩ := SnPair.compactify U
  have hc : IsCompactCurve X.bar := ⟨h.of_dominantOpen X.j, X.projective⟩
  have := h.connected
  exact ⟨X,rfl,hc.exists_boundary X.j⟩

theorem CurveCaps.assemblyStep : CurveCaps where
  compactify h := by
    obtain ⟨X,rfl,I,_,d,hc⟩ := h.sncap
    exact ⟨⟨_, _, d, X.j, hc⟩⟩
  cut h := h.cut

end OAI.NumberTheory.Transcendence.MixedTate
