module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.QGeometry
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! # Curves and dimension -/

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate

public theorem QDimension.assemblyStep : QDimension where
  irred X _ _ := by
    have := X.π.isIntegral_of_smooth
    infer_instance
  dim X _ _ h := by
    rw [← X.π.rdim_eq_dim Classical.ofNonempty, h, Nat.cast_one]

public lemma isCurve_iff [QConnectivity] (X : SchFT qbar) :
    IsCurve X ↔ Smooth X.π ∧ ConnectedSpace X.X ∧ topologicalKrullDim X.X = 1 := by
  rw [← and_assoc]
  constructor
  · rintro ⟨hs,hd,h⟩
    have := (QConnectivity.anal X).mpr h
    let _dim := QDimension.assemblyStep
    exact ⟨⟨hs,this⟩, QDimension.dim X hd⟩
  · rintro ⟨⟨hs,h⟩,hd⟩
    refine ⟨hs,fun x => ?_,(QConnectivity.anal X).mp h⟩
    exact_mod_cast (X.π.rdim_eq_dim x).trans hd

end OAI.NumberTheory.Transcendence.MixedTate
