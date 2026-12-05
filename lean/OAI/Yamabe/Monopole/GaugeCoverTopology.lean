module
public import OAI.Yamabe.Monopole.GaugeWinding
public import OAI.Yamabe.Winding.PathLift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected

namespace OAI

public section
namespace Yamabe.Monopole.UniversalGaugeCover

open scoped Real unitInterval

lemma toLift0_cover : Winding.CoveringHom toLift0 := by
  let m := Homeomorph.mulLeft₀ (2 * π) (by positivity)
  have h := Circle.isCoveringMap_exp.isLocalHomeomorph.comp m.isLocalHomeomorph
  have hs := Circle.exp_surjective.comp m.surjective
  apply Winding.CoveringHom.of_local_homeomorph
  · change IsLocalHomeomorph (Prod.map (id : (Fin 3 → Sp1) → _) (Circle.exp ∘ m))
    intro x
    obtain ⟨e,hx,eq⟩ := h x.2
    refine ⟨(OpenPartialHomeomorph.refl _).prod e, ⟨by trivial, hx⟩, ?_⟩
    rw [eq]; rfl
  · intro g
    obtain ⟨t,ht⟩ := hs (CoveringGaugeGroup.last g)
    exact ⟨mk (fun i => CoveringGaugeGroup.pr i g) t, CoveringGaugeGroup.ext (fun _ => rfl) ht⟩

lemma cover0 : Winding.CoveringHom toGau0 :=
  Winding.CoveringHom.comp (p := GaugeGroup.proj0) ⟨GaugeGroup.proj0_surjective, GaugeGroup.proj0_cover⟩ toLift0_cover

instance : PathConnectedSpace UniversalGaugeCover := by
  change PathConnectedSpace ((Fin 3 → Sp1) × ℝ)
  infer_instance

noncomputable instance : MeasurableSpace UniversalGaugeCover :=
  inferInstanceAs (MeasurableSpace ((Fin 3 → Sp1) × ℝ))
instance : BorelSpace UniversalGaugeCover :=
  inferInstanceAs (BorelSpace ((Fin 3 → Sp1) × ℝ))

@[simp] lemma wind_const (b : GaugeGroup) : wind (fun _ => b) = 1 :=
  cover0.wind_const b

lemma wind_of_lift {γ : I → GaugeGroup} {g : I → UniversalGaugeCover} (cg : Continuous g)
    (eq : ∀ t, toGau0 (g t) = γ t) : wind γ = (g 0)⁻¹ * g 1 :=
  cover0.wind_of_lift cg eq

lemma proj_wind_loop {γ : I → GaugeGroup} (c : Continuous γ) (e : γ 0 = γ 1) :
    toGau0 (wind γ) = 1 :=
  cover0.proj_wind_loop c e

lemma wind_mul {γ η : I → GaugeGroup} (c : Continuous γ) (d : Continuous η)
    (e : γ 0 = γ 1) : wind (fun t => γ t * η t) = wind γ * wind η :=
  cover0.wind_mul c d e

lemma wind_inv {γ : I → GaugeGroup} (c : Continuous γ) (e : γ 0 = γ 1) :
    wind (fun t => (γ t)⁻¹) = (wind γ)⁻¹ :=
  cover0.wind_inv c e

end Yamabe.Monopole.UniversalGaugeCover

end

end OAI
