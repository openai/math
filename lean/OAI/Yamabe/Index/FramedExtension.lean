module

public import OAI.Yamabe.Index.GaugeFragmentation
public import OAI.Yamabe.Index.PointwiseFactorization
import Mathlib.Data.Int.Order.Units
import OAI.Yamabe.Manifolds.Lie.GermExtension

namespace OAI

/-!
# Extending gauge factor certificates over the bundle
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole
open scoped Quaternion Yamabe.NormedInstances

public noncomputable section

open Filter Topology

private lemma hk_sign {M : Type*} [Monoid M] (χ : Mˣ →* ℤˣ)
    (d k : Mˣ) (h : M) (hc : h * k * h = (d : M) * k) :
    χ d = 1 := by
  have he : (h * k)^2 = ((d * k^2 : Mˣ) : M) := by
    rw [sq, ← mul_assoc, hc, mul_assoc, Units.val_mul, sq, Units.val_mul]
  simpa only [map_mul, map_pow, Int.units_sq, mul_one] using chi_eq_one_of_sq χ he

variable {X : Type} [TopologicalSpace X] [Space X] [HasSmoothBumps ⊤ X] {z : X}

private lemma cutoff (a : CoveringGaugeGroup) {t : X → CoveringGaugeGroup} (he : t =ᶠ[𝓝 z] 1) :
    ∃ u : X → CoveringGaugeGroup, Smooth ⊤ u ∧ u =ᶠ[𝓝 z] 1 ∧ ∀ x, t x ≠ 1 → u x = a := by
  obtain ⟨v, hv, hz, hs⟩ := Lie.extend_germ CoveringGaugeGroup
    (show SmoothAt ⊤ (fun _ => a⁻¹) z from smoothAt_const) (show {x | t x = 1} ∈ 𝓝 z from he)
  refine ⟨fun x => a * v x, smooth_const.gmul hv, ?_, ?_⟩
  · filter_upwards [hz] with x hx using by simp [hx]
  · intro x hx
    change a * v x = a
    rw [image_eq_one_of_notMem_mulTSupport (fun hm => hx (hs hm)), mul_one]

variable [T1Space X] {B : Bundle X SpinGaugeGroup} {f : X → SpinGaugeGroup} {t : X → CoveringGaugeGroup}

private lemma positive_nodeFactor (had : FiberAdjointFormula) (i : Fin 3)
    (hf : B.SmoothFrameOn ⊤ f {z}ᶜ)
    (ht : Smooth ⊤ t) (he : t =ᶠ[𝓝 z] 1) :
    Positive B (twist f (GaugeGroup.proj ∘ nodeFactor i ∘ t)) := by
  let g := GaugeGroup.proj ∘ nodeFactor i ∘ t
  have hg : B.Gauge B ⊤ (twist f g) := by
    refine gauge_twist hf (GaugeGroup.proj.smooth.comp ((smooth_nodeFactor i).comp ht)) ?_
    filter_upwards [he] with x hx
    simp [g, hx, nodeFactor_one]
  let h : symbolEndomorphisms B :=
    ⟨frameConjugation f (nodeHalfAction i ∘ t), isSymbolSymmetry_frameConjugation hf ((smooth_H i).comp ht) (fun _ => H_comm i _)
      (fun _ => Commute.one_left _) (by
        filter_upwards [he] with x hx
        simp [hx, H_one])⟩
  obtain ⟨u, hu, huz, huk⟩ := cutoff (K i) he
  have kh {v : X → CoveringGaugeGroup} (hv : Smooth ⊤ v) (hvz : v =ᶠ[𝓝 z] 1) :
      IsSymbolSymmetry B (frameConjugation f (conjugatingAction ∘ v)) :=
    isSymbolSymmetry_frameConjugation hf (smooth_key.comp hv) (fun _ => key_comm _) (key_one_comm had) (hvz.fun_comp conjugatingAction)
  let k : SymbolAutomorphisms B := {
    val := ⟨frameConjugation f (conjugatingAction ∘ u), kh hu huz⟩
    inv := ⟨frameConjugation f (conjugatingAction ∘ u⁻¹), kh hu.ginv (by simpa using huz.inv)⟩
    val_inv := Subtype.ext <| show frameConjugation f _ * frameConjugation f _ = 1 by
      rw [← map_mul, ← map_one (frameConjugation f)]
      exact congrArg _ (funext fun _ => key_mul_inv _)
    inv_val := Subtype.ext <| show frameConjugation f _ * frameConjugation f _ = 1 by
      rw [← map_mul, ← map_one (frameConjugation f)]
      exact congrArg _ (funext fun _ => key_inv_mul _) }
  refine ⟨hg, fun χ => hk_sign χ (gaugeAutomorphism hg) k h (Subtype.ext ?_)⟩
  change frameConjugation f _ * frameConjugation f _ * frameConjugation f _ = sectionAction (twist f g) * frameConjugation f _
  rw [← frameConjugation_sectionAction, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg _ (funext fun x => H_cert had i (t x) (u x) (huk x))

lemma positive_framed (had : FiberAdjointFormula) (hf : B.SmoothFrameOn ⊤ f {z}ᶜ)
    (ht : Smooth ⊤ t) (he : t =ᶠ[𝓝 z] 1) :
    Positive B (twist f (GaugeGroup.proj ∘ t)) := by
  let g i := GaugeGroup.proj ∘ nodeFactor i ∘ t
  have hp (i) : Positive B (twist f (g i)) := positive_nodeFactor had i hf ht he
  have eq : g 0 * g 1 * g 2 = GaugeGroup.proj ∘ t := by
    funext x
    simp only [Pi.mul_apply, g, Function.comp_apply, ← map_mul, nodeFactor_prod]
  rw [← eq, map_mul, map_mul]
  exact ((hp 0).mul (hp 1)).mul (hp 2)

end
end Yamabe.Index.GaugeSign

end OAI
