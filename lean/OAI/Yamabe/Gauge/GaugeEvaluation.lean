module

public import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Monopole.SpinGaugeAdjoint
import OAI.Yamabe.Manifolds.Bundle.Basic
public import OAI.Yamabe.Manifolds.Lie.Adjoint

namespace OAI

/-!
# Evaluation and restriction of Sobolev gauges

Smooth gauges define Sobolev gauges of every admissible order. Restriction
to a lower order and evaluation at a point respect the group operations.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Gauge.SobolevGaugeGroup
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Sobolev
open Filter Topology
open scoped Yamabe.NormedInstances

sobDomain X
variable [CompactSpace X] (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] (m : ℕ) [HighOrder m]

/-- Inclusion of smooth gauges. -/
def ofSmooth (u : X → SpinGaugeGroup) (hu : B.Gauge B ⊤ u) : SobolevGaugeGroup B m :=
  mk u (sobolevGauge_of_smooth B m hu.rotationBundle (by exact hu.smoothBundleMap.of_le le_top))

@[simp] theorem val_ofSmooth (u : X → SpinGaugeGroup) (hu : B.Gauge B ⊤ u) :
    (ofSmooth B m u hu).val = u := rfl

/-- Lowering map. -/
def lower (l : ℕ) [HighOrder l] (h : l ≤ m) : SobolevGaugeGroup B m →G SobolevGaugeGroup B l :=
  (exists_lower B m l h).choose

variable {B m}

@[simp] theorem val_lower {l : ℕ} [HighOrder l] (h : l ≤ m) (g : SobolevGaugeGroup B m) :
    (lower B m l h g).val = g.val :=
  (exists_lower B m l h).choose_spec g

theorem lower_injective {l : ℕ} [HighOrder l] (h : l ≤ m) :
    Function.Injective (lower B m l h) := by
  intro g g' hh
  apply val_injective
  simpa only [val_lower] using congrArg val hh

@[simp] theorem dLie_lower {l : ℕ} [HighOrder l] (h : l ≤ m) (ξ : Lie (SobolevGaugeGroup B m)) (x : X) :
    (lower B m l h).dLie ξ x = ξ x := by
  have he : (eval x).comp (lower B m l h) = eval x :=
    SmoothGroupHom.ext fun g => congrFun (val_lower h g) x
  have := congrArg (fun f => SmoothGroupHom.dLie f ξ) he
  rw [SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply, dLie_eval, dLie_eval] at this
  exact congrArg Prod.snd this

theorem compact_dLie_lower (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] {l : ℕ} [HighOrder l]
    (hlt : l < m) : IsCompactOperator (lower B m l hlt.le).dLie :=
  compact_of_lower B m l hlt _ (dLie_lower hlt.le)

omit [Domain X] [CompactSpace X] [Fact (B.Regular ⊤)] [HighOrder m] in
private theorem vert_id (g : SobolevGaugeGroup B m) (x : X) :
    SpinGaugeGroup.gauge (SpinGaugeGroup.vert (g x)) = g x := by simp [SpinGaugeGroup.gauge_vert, g.rot]

/-- Evaluation homomorphism, landing in `Monopole.GaugeGroup`. -/
def gaugeEvaluation (x : X) : SobolevGaugeGroup B m →G Monopole.GaugeGroup where
  toFun g := SpinGaugeGroup.vert (g x)
  map_one' := SpinGaugeGroup.gauge_injective (by rw [vert_id, map_one]; rfl)
  map_mul' _ _ := SpinGaugeGroup.gauge_injective (by rw [vert_id, map_mul, vert_id, vert_id]; rfl)
  smooth' := SpinGaugeGroup.smooth_vert.comp (eval x).smooth

@[simp] theorem gauge_gaugeEvaluation (x : X) (g : SobolevGaugeGroup B m) :
    SpinGaugeGroup.gauge (gaugeEvaluation x g) = g x :=
  vert_id g x

@[simp] theorem dLie_gaugeEvaluation (x : X) (ξ : Lie (SobolevGaugeGroup B m)) :
    (gaugeEvaluation (B := B) (m := m) x).dLie ξ = ξ x := by
  have he : SpinGaugeGroup.gauge.comp (gaugeEvaluation (B := B) (m := m) x) = eval x :=
    SmoothGroupHom.ext fun g => gauge_gaugeEvaluation x g
  have := congrArg (fun f => SmoothGroupHom.dLie f ξ) he
  rw [SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply, SpinGaugeGroup.dLie_gauge, dLie_eval] at this
  exact congrArg Prod.snd this

@[simp] theorem Ad_apply (g : SobolevGaugeGroup B m) (ξ : Lie (SobolevGaugeGroup B m)) (x : X) :
    Lie.Ad (SobolevGaugeGroup B m) g ξ x = SpinGaugeGroup.adGauge (g x) (ξ x) := by
  have := (eval (B := B) (m := m) x).dLie_Ad g ξ
  rw [dLie_eval, dLie_eval, SpinGaugeGroup.lie_Ad] at this
  exact congrArg Prod.snd this

section Families
variable {T : Type} [TopologicalSpace T] [Space T]
  {n : ℕ∞} {s : Set T} {t : T}
  {f : T → SobolevGaugeGroup B m}

@[jet] theorem hMixW_val (hf : SmoothWithin n f s t) (x : X) :
    B.MixedMapWithin B n m (fun t => (f t).val) s t x :=
  smoothWithin_iff_hMixW.mp hf x

theorem smoothAt_iff_mixedMap :
    SmoothAt n f t ↔ ∀ x, B.MixedMap B n m (fun t => (f t).val) t x :=
  smoothWithin_iff_hMixW

theorem smooth_iff_mixedMap :
    Smooth n f ↔ ∀ t x, B.MixedMap B n m (fun t => (f t).val) t x :=
  forall_congr' fun _ => smoothAt_iff_mixedMap

theorem smooth_of_smooth
    (hf : (B.pull Prod.snd).SmoothBundleMap (B.pull Prod.snd) ⊤ (fun p : T × X => f p.1 p.2)) :
    Smooth ⊤ f := by
  obtain ⟨f', he, hf'⟩ := exists_smooth_family B m (u := fun t => (f t).val)
    (fun t => (f t).rot) hf
  have he' : f' = f := funext fun t => ext (he t)
  exact he' ▸ hf'

end Families

end Yamabe.Gauge.SobolevGaugeGroup

end

end

end OAI
