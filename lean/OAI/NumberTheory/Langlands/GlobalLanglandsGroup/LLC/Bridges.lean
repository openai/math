module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC.Assembly
public import OAI.NumberTheory.Langlands.IndFiniteAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Globalization.Global
import OAI.NumberTheory.Langlands.UnitaryInd
import OAI.NumberTheory.Langlands.FiniteInd
import OAI.NumberTheory.Langlands.LocalMaps
import OAI.NumberTheory.Langlands.ConductorStd
import OAI.NumberTheory.Langlands.SinglePlaceGlobalization

/-! Supply auxiliary inputs to LLC. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC

open ScRec

private def equiv {A B : Type} [NontriviallyNormedField A] [NontriviallyNormedField B]
    (e : A ≃+* B) (he : Isometry e) : ContinuousRingEquiv A B :=
  ⟨e, he.continuous, (⟨e.toEquiv, he⟩ : A ≃ᵢ B).symm.continuous⟩

lemma fields : Fields where
  realize L _ _ _ := by
    obtain ⟨F, _, _, v, e, h⟩ := exists_global_fin L
    exact ⟨F, _, inferInstance, v, ⟨equiv e h⟩⟩
  globalize v _ _ _ _ f hf := by
    obtain ⟨E, _, _, g, w, e, _, h, he, hf'⟩ := v.globalize f hf
    refine ⟨E, _, inferInstance, g, w, (equiv e he).symm, h, fun x => ?_⟩
    rw [← hf']
    exact e.symm_apply_apply _

lemma lifts : Lifts where
  exists_lift f v w h :=
    let b : LocalMaps f := default
    ⟨⟨b.finite v ⟨w, h⟩, b.cont_fin .., b.comm_fin _ _⟩⟩

lemma indUnitary (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] : IndUnitary K where
  ind a _ hp := hp.ind a.map

lemma single [Satake.Classify] (g : ∀ (F : Type) [Field F] [NumberField F], Globalization F) :
    Single where
  usc v σ := by
    obtain ⟨π, h, s⟩ := (g _).single v σ
    exact ⟨π, h, fun w hw => (HilbDual.spherical_toIrr _).mpr (s w hw)⟩

private lemma weight_eq {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (P : WDParam K) : weight P = P.augArtin K := by
  rw [weight, conductor_stdCharacter, Param.augArtin]
  push_cast
  rw [mul_comm, mul_comm _ (P.dim : ℝ)]

lemma balanced [LocalWeil.IndFiniteAPI] : ScRec.Balanced where
  one f hf := by
    have i := LocalWeil.indFinite_map f hf
    rw [weight_eq, weight_eq, ← Param.ind_sp _ i.toGoodInd, i.augArtin, Param.one_sp_zero]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC
