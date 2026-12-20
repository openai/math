module

public import OAI.NumberTheory.RankCircuits.XL.Reef.Transport
public import OAI.NumberTheory.RankCircuits.EC.Atlas
import OAI.NumberTheory.RankCircuits.EC.Standard
import OAI.NumberTheory.RankCircuits.EC.MetricExists
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model

/-!
# Passing to the torus model

Combines existing OAI.NumberTheory.RankCircuits inputs to express the complex points of
any elliptic curve over ℚ as the points of the complex torus model,
compatibly with the field-automorphism action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Descent
open OAI.NumberTheory.RankCircuits EC XL

abbrev PointsOf (W : WeierstrassCurve ℚ) (Ω : Type) [Field Ω] [CharZero Ω] :=
  Reef.Pt (Reef.spread W Ω)

/-- Identification of complex points. -/
structure Frame (W : WeierstrassCurve ℚ) (E : Model) where
  equiv : PointsOf W ℂ ≃+ Pt
  equiv_act (g : ℂ ≃+* ℂ) (P) : equiv (Reef.Pt.act g.toRingHom P) = E.auto g (equiv P)

section

private lemma standardCurve (a b : ℤ) (F : Type) [Field F]
    (D : WeierstrassCurve F) (hd : D = (shortCurve a b).map (Int.castRingHom F))
    (hs : Smooth a b F) :
    ∃ C : Curve a b F (Reef.Pt D), C.x = Reef.Pt.x ∧ C.y = Reef.Pt.y := by
  classical
  subst D
  refine ⟨standard.curve hs,?_,?_⟩ <;> funext P <;> cases P <;> rfl


set_option backward.isDefEq.respectTransparency false in
private lemma short_frame (E : Model) :
    Nonempty (Frame ((shortCurve E.a E.b).map (Int.castRingHom ℚ)) E) := by
  let W := (shortCurve E.a E.b).map (Int.castRingHom ℚ)
  obtain ⟨C,hx,hy⟩ := standardCurve _ _ ℂ (Reef.spread W ℂ) (by
    unfold Reef.spread W
    rw [WeierstrassCurve.map_map]
    congr 1) E.smooth
  have hsur : Function.Surjective (C.map E.curve (RingHom.id ℂ)) :=
    fun _ ↦ (C.mem_range ..).mpr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  refine ⟨AddEquiv.ofBijective _ ⟨C.map_injective ..,hsur⟩, fun g P ↦ ?_⟩
  simp only [AddEquiv.ofBijective_apply, E.auto_eq_map]
  exact E.curve.ext (by simp) (by simp [hx]) (by simp [hy])

private lemma short_frame_of_change (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (c : WeierstrassCurve.VariableChange ℚ) (E : Model)
    (hc : c • W = (shortCurve E.a E.b).map (Int.castRingHom ℚ)) :
    Nonempty (Frame W E) := by
  obtain ⟨F⟩ := short_frame E
  refine ⟨(Reef.Pt.spreadChange c hc).trans F.equiv, fun g P ↦ ?_⟩
  rw [AddEquiv.trans_apply, Reef.Pt.spreadChange_act, F.equiv_act, AddEquiv.trans_apply]


theorem exists_frame (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ E : Geo, Nonempty (Frame W E.toModel) := by
  obtain ⟨D,⟨h₁,h₂,h₃,hD⟩,c,hc⟩ := HW.exists_short W
  have h : D = shortCurve D.a₄ D.a₆ := by ext <;> simp [shortCurve,h₁,h₂,h₃]
  rw [h, shortCurve_delta, discriminant] at hD
  rw [h] at hc
  obtain ⟨_,hf⟩ := exists_fits (right_ne_zero_of_mul hD)
  obtain ⟨E,he⟩ := hf.model.exists_geo
  exact ⟨E, he.symm ▸ short_frame_of_change W c hf.model hc⟩

end

end OAI.NumberTheory.ShaFiniteness.Descent
